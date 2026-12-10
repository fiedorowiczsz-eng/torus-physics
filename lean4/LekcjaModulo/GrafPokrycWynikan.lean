/-
Copyright (c) 2026 Szymon Fiedorowicz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Szymon Fiedorowicz
-/
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.LSeries.RiemannZeta
import LekcjaModulo.TorusFraktalHolonomia
import LekcjaModulo.ZanurzenieFraktal3D
import LekcjaModulo.ArytmetykaObiegow
import LekcjaModulo.DodatekE_Atlas
import LekcjaModulo.RHObwarzanek
import LekcjaModulo.FrobeniusDzetaKrzywej
import LekcjaModulo.FrobeniusSzeregZbiezny
import LekcjaModulo.FrobeniusAnalityka
import LekcjaModulo.RzutLustra
import LekcjaModulo.JednoLustro
import LekcjaModulo.SilnikFizyczny
import LekcjaModulo.AtomyMendelejew

/-!
# Graf Pokryć i Wynikań (`0 sorry`, `0` obcych aksjomatów)

Moduł spina dwa nurty formalizacji:
1. **Pień Przyczynowy Ksiąg I–VIII** (twierdzenia bezwarunkowe z `LekcjaModulo`):
   od holonomii kardioidy `1/5` i kształtu wymuszonego `j`, przez Hipotezę Riemanna Weila
   dla `y² = x³ − x` nad `𝔽_p`, lustro i falę Hardy'ego `Z(t)` nad `ℂ`, po spinor Hopfa,
   grupę `SL(2,ℂ)`, sferę Focka `S³ → Mendelejew 118` i zegarową grawitację.
2. **Analiza strukturalna sieci `abc` / GRH / Skolem i brutalne filtry nad `ℤ`:**
   - definicja radykału `rad(n)` i trójka Reyssata (`2 + 3¹⁰·109 = 23⁵`),
   - pochodna arytmetyczna nad `ℕ` (reguła Leibniza przy mnożeniu vs brak addytywności),
   - bezwarunkowe twierdzenie Masona–Stothersa (`abc` dla wielomianów przez Wronskian),
   - bezwarunkowe implikacje domina z jawnie zdefiniowanych hipotez otwartych (`def : Prop`):
     efektywna `abc → Fermat / Pillai–Catalan / Hall`, `GRH → RiemannHypothesis`,
     macierz hermitowska → prosta krytyczna `Re(½ + iE) = ½`, ograniczony Skolem → pętla.

Brak `sorry`, `admit`, własnych `axiom`, `Float` oraz `native_decide`.
-/

set_option autoImplicit false

namespace LekcjaModulo.GrafPokrycWynikan

open scoped BigOperators
open Complex Finset

/-! ## 1. Radykał liczby naturalnej i filtr trójki Reyssata -/

/-- Radykał liczby naturalnej `n`: iloczyn wszystkich różnych dzielników pierwszych `n`. -/
def radykal (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors, p

/-- Radykał liczby naturalnej zawsze ją dzieli. -/
theorem radykal_dvd (n : ℕ) : radykal n ∣ n :=
  Nat.prod_primeFactors_dvd n

/-- Dla niezerowej liczby naturalnej `n` zachodzi `radykal n ≤ n`. -/
theorem radykal_le {n : ℕ} (hn : n ≠ 0) : radykal n ≤ n :=
  Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (radykal_dvd n)

/-- Czynniki pierwsze iloczynu potęg pokrywają się z podzbiorem czynników podstawy. -/
theorem radykal_poteg_iloczynu_le {x y z m n k : ℕ}
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) :
    radykal (x ^ m * y ^ n * z ^ k) ≤ x * y * z := by
  have hsub : (x ^ m * y ^ n * z ^ k).primeFactors ⊆ (x * y * z).primeFactors := by
    intro p hp
    rw [Nat.mem_primeFactors] at hp ⊢
    rcases hp with ⟨hp_prime, hp_dvd, _⟩
    refine ⟨hp_prime, ?_, mul_ne_zero (mul_ne_zero hx hy) hz⟩
    rcases hp_prime.dvd_mul.mp hp_dvd with hxy | hzk
    · rcases hp_prime.dvd_mul.mp hxy with hxm | hyn
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (hp_prime.dvd_of_dvd_pow hxm) y) z
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hp_prime.dvd_of_dvd_pow hyn) x) z
    · exact dvd_mul_of_dvd_right (hp_prime.dvd_of_dvd_pow hzk) (x * y)
  have hdvd1 :
      radykal (x ^ m * y ^ n * z ^ k) ∣ ∏ p ∈ (x * y * z).primeFactors, p :=
    Finset.prod_dvd_prod_of_subset _ _ id hsub
  have hdvd2 : radykal (x ^ m * y ^ n * z ^ k) ∣ x * y * z :=
    hdvd1.trans (Nat.prod_primeFactors_dvd (x * y * z))
  exact Nat.le_of_dvd
    (mul_pos (mul_pos (Nat.pos_of_ne_zero hx) (Nat.pos_of_ne_zero hy)) (Nat.pos_of_ne_zero hz))
    hdvd2

/-- Wariant ograniczenia radykału dla środkowego czynnika w potędze `1`. -/
theorem radykal_potega_srodek_le {x y z m k : ℕ}
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) :
    radykal (x ^ m * y * z ^ k) ≤ x * y * z := by
  have h := radykal_poteg_iloczynu_le (m := m) (n := 1) (k := k) hx hy hz
  simpa only [pow_one] using h

/-- **Brutalny Filtr 1 — Trójka Reyssata** (`2 + 3¹⁰·109 = 23⁵`):
konkretna względnie pierwsza trójka pokazująca `427 · rad(abc) < c` (czyli `c ≰ rad(abc)`),
ale bezpiecznie spełniająca wykładnik `c < rad(abc)²`. -/
theorem filtr_trojka_reyssata :
    2 + 3 ^ 10 * 109 = 23 ^ 5 ∧
    Nat.Coprime 2 (3 ^ 10 * 109) ∧
    Nat.Coprime (3 ^ 10 * 109) (23 ^ 5) ∧
    radykal (2 * (3 ^ 10 * 109) * 23 ^ 5) = 15042 ∧
    427 * radykal (2 * (3 ^ 10 * 109) * 23 ^ 5) < 23 ^ 5 ∧
    ¬ (23 ^ 5 ≤ radykal (2 * (3 ^ 10 * 109) * 23 ^ 5)) ∧
    23 ^ 5 < radykal (2 * (3 ^ 10 * 109) * 23 ^ 5) ^ 2 := by
  have h2p : Nat.Prime 2 := by norm_num
  have h3p : Nat.Prime 3 := by norm_num
  have h109p : Nat.Prime 109 := by norm_num
  have h23p : Nat.Prime 23 := by norm_num
  have hrad : radykal (2 * (3 ^ 10 * 109) * 23 ^ 5) = 15042 := by
    unfold radykal
    rw [Nat.primeFactors_mul (by norm_num) (by norm_num)]
    rw [Nat.primeFactors_mul (by norm_num) (by norm_num)]
    rw [Nat.primeFactors_mul (by norm_num) (by norm_num)]
    rw [Nat.primeFactors_pow 3 (by norm_num)]
    rw [Nat.primeFactors_pow 23 (by norm_num)]
    rw [h2p.primeFactors, h3p.primeFactors, h109p.primeFactors, h23p.primeFactors]
    have hset : ({2} ∪ ({3} ∪ {109}) ∪ {23} : Finset ℕ) = {2, 3, 109, 23} := by
      ext p
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, or_assoc]
    rw [hset,
        Finset.prod_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num),
        Finset.prod_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num),
        Finset.prod_insert (by simp only [Finset.mem_singleton]; norm_num),
        Finset.prod_singleton]
    norm_num
  have heq : 2 + 3 ^ 10 * 109 = 23 ^ 5 := by norm_num
  have hcop1 : Nat.Coprime 2 (3 ^ 10 * 109) := by norm_num
  have hcop2 : Nat.Coprime (3 ^ 10 * 109) (23 ^ 5) := by norm_num
  refine ⟨heq, hcop1, hcop2, hrad, ?_, ?_, ?_⟩ <;> rw [hrad] <;> norm_num

/-! ## 2. Pochodna arytmetyczna nad `ℕ` vs twierdzenie Masona–Stothersa -/

/-- Klasyczna pochodna arytmetyczna liczby naturalnej `n' = ∑_{p | n} v_p(n) · (n / p)`. -/
def pochodnaArytm (n : ℕ) : ℕ :=
  n.factorization.sum (fun p k => k * (n / p))

/-- Na każdej liczbie pierwszej `p` pochodna arytmetyczna wynosi dokładnie `1`. -/
theorem pochodnaArytm_prime {p : ℕ} (hp : p.Prime) :
    pochodnaArytm p = 1 := by
  unfold pochodnaArytm
  rw [hp.factorization, Finsupp.sum_single_index (by simp)]
  simp [Nat.div_self hp.pos]

private lemma mul_div_prime_eq_div_mul {m n p : ℕ}
    (hp : p ∈ m.primeFactors) :
    (m * n) / p = (m / p) * n := by
  have hdvd : p ∣ m := Nat.dvd_of_mem_primeFactors hp
  exact (Nat.div_mul_right_comm hdvd n).symm

/-- Reguła Leibniza dla mnożenia: `(m·n)' = m'·n + m·n'`. -/
theorem pochodnaArytm_mul {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    pochodnaArytm (m * n) = pochodnaArytm m * n + m * pochodnaArytm n := by
  unfold pochodnaArytm
  rw [Nat.factorization_mul hm hn]
  have hsum :
      (m.factorization + n.factorization).sum (fun p k => k * ((m * n) / p)) =
        m.factorization.sum (fun p k => k * ((m * n) / p)) +
          n.factorization.sum (fun p k => k * ((m * n) / p)) := by
    apply Finsupp.sum_add_index'
    · intro p; simp
    · intro p a b; ring
  rw [hsum]
  have hL :
      m.factorization.sum (fun p k => k * ((m * n) / p)) =
        m.factorization.sum (fun p k => k * (m / p)) * n := by
    rw [Finsupp.sum_mul]
    refine Finset.sum_congr rfl (fun p hp => ?_)
    dsimp only
    have hmem : p ∈ m.primeFactors := Nat.support_factorization m ▸ hp
    rw [mul_div_prime_eq_div_mul hmem]
    ring
  have hR :
      n.factorization.sum (fun p k => k * ((m * n) / p)) =
        m * n.factorization.sum (fun p k => k * (n / p)) := by
    rw [Finsupp.mul_sum]
    refine Finset.sum_congr rfl (fun p hp => ?_)
    dsimp only
    have hmem : p ∈ n.primeFactors := Nat.support_factorization n ▸ hp
    rw [mul_comm m n, mul_div_prime_eq_div_mul hmem]
    ring
  rw [hL, hR]

/-- **Brutalny Filtr 2 — Brak addytywności pochodnej arytmetycznej nad `ℕ`:**
dla `3 + 5 = 8 = 2³` zachodzi `(3 + 5)' = 12 ≠ 3' + 5' = 2`. -/
theorem pochodnaArytm_brak_addytywnosci :
    pochodnaArytm 3 = 1 ∧
    pochodnaArytm 5 = 1 ∧
    pochodnaArytm (3 + 5) = 12 ∧
    pochodnaArytm (3 + 5) ≠ pochodnaArytm 3 + pochodnaArytm 5 := by
  have h3 : pochodnaArytm 3 = 1 := pochodnaArytm_prime (by norm_num)
  have h5 : pochodnaArytm 5 = 1 := pochodnaArytm_prime (by norm_num)
  have h8 : pochodnaArytm 8 = 12 := by
    have h2p : Nat.Prime 2 := by norm_num
    unfold pochodnaArytm
    have hfac : (8 : ℕ).factorization = Finsupp.single 2 3 := by
      rw [show (8 : ℕ) = 2 ^ 3 by norm_num, Nat.factorization_pow, h2p.factorization]
      simp [Finsupp.smul_single]
    rw [hfac, Finsupp.sum_single_index (by simp)]
  have hsum : pochodnaArytm (3 + 5) = 12 := by
    simpa [show (3 + 5 : ℕ) = 8 by norm_num] using h8
  refine ⟨h3, h5, hsum, ?_⟩
  omega

/-- **Twierdzenie Masona–Stothersa (`abc` dla wielomianów przez Wronskian):**
ponieważ pochodna wielomianu `d/dt` jest jednocześnie addytywna i spełnia regułę Leibniza,
dla dowolnej względnie pierwszej trójki `a + b = c` części bezwielokrotne wiążą stopnie
bez żadnych założeń otwartych. -/
theorem mason_stothers_wielomiany {K : Type*} [Field K]
    {a b c ga gb gc : Polynomial K}
    (habc : a + b = c)
    (hcop : IsCoprime a b)
    (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hc0 : c ≠ 0)
    (hga1 : ga ∣ a) (hga2 : ga ∣ Polynomial.derivative a)
    (hgb1 : gb ∣ b) (hgb2 : gb ∣ Polynomial.derivative b)
    (hgc1 : gc ∣ c) (hgc2 : gc ∣ Polynomial.derivative c)
    (hW : a * Polynomial.derivative b - Polynomial.derivative a * b ≠ 0) :
    c.natDegree + 1 ≤
      (a.natDegree - ga.natDegree) +
        (b.natDegree - gb.natDegree) +
        (c.natDegree - gc.natDegree) := by
  let W : Polynomial K := a * Polynomial.derivative b - Polynomial.derivative a * b
  have hW_c : W = c * Polynomial.derivative b - Polynomial.derivative c * b := by
    dsimp [W]
    rw [← habc, Polynomial.derivative_add]
    ring
  have hgaW : ga ∣ W := dvd_sub (dvd_mul_of_dvd_left hga1 _) (dvd_mul_of_dvd_left hga2 _)
  have hgbW : gb ∣ W := dvd_sub (dvd_mul_of_dvd_right hgb2 _) (dvd_mul_of_dvd_right hgb1 _)
  have hgcW : gc ∣ W := by
    rw [hW_c]
    exact dvd_sub (dvd_mul_of_dvd_left hgc1 _) (dvd_mul_of_dvd_left hgc2 _)
  rcases hcop with ⟨u, v, huv⟩
  have hcop_ab_gc : IsCoprime ga gb := by
    rcases hga1 with ⟨qa, rfl⟩
    rcases hgb1 with ⟨qb, rfl⟩
    exact ⟨u * qa, v * qb, by linear_combination huv⟩
  have hcop_ac : IsCoprime a c := ⟨u - v, v, by rw [← habc]; linear_combination huv⟩
  have hcop_bc : IsCoprime b c := ⟨v - u, u, by rw [← habc]; linear_combination huv⟩
  have hcop_agc : IsCoprime ga gc := by
    rcases hcop_ac with ⟨u1, v1, h1⟩
    rcases hga1 with ⟨qa, rfl⟩
    rcases hgc1 with ⟨qc, rfl⟩
    exact ⟨u1 * qa, v1 * qc, by linear_combination h1⟩
  have hcop_bgc : IsCoprime gb gc := by
    rcases hcop_bc with ⟨u2, v2, h2⟩
    rcases hgb1 with ⟨qb, rfl⟩
    rcases hgc1 with ⟨qc, rfl⟩
    exact ⟨u2 * qb, v2 * qc, by linear_combination h2⟩
  have hcop_mul : IsCoprime (ga * gb) gc := hcop_agc.mul_left hcop_bgc
  have hgabW : ga * gb ∣ W := hcop_ab_gc.mul_dvd hgaW hgbW
  have hgabcW : ga * gb * gc ∣ W := hcop_mul.mul_dvd hgabW hgcW
  have hdeg_g_le : (ga * gb * gc).natDegree ≤ W.natDegree :=
    Polynomial.natDegree_le_of_dvd hgabcW hW
  have hga0 : ga ≠ 0 := fun h => ha0 (by rw [h, zero_dvd_iff] at hga1; exact hga1)
  have hgb0 : gb ≠ 0 := fun h => hb0 (by rw [h, zero_dvd_iff] at hgb1; exact hgb1)
  have hgc0 : gc ≠ 0 := fun h => hc0 (by rw [h, zero_dvd_iff] at hgc1; exact hgc1)
  have hdeg_prod : (ga * gb * gc).natDegree = ga.natDegree + gb.natDegree + gc.natDegree := by
    rw [Polynomial.natDegree_mul (mul_ne_zero hga0 hgb0) hgc0]
    rw [Polynomial.natDegree_mul hga0 hgb0]
  have ha_pos : a.natDegree ≠ 0 ∨ b.natDegree ≠ 0 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨ca, hca⟩ := Polynomial.natDegree_eq_zero.mp hcon.1
    obtain ⟨cb, hcb⟩ := Polynomial.natDegree_eq_zero.mp hcon.2
    have hda : Polynomial.derivative a = 0 := by rw [← hca, Polynomial.derivative_C]
    have hdb : Polynomial.derivative b = 0 := by rw [← hcb, Polynomial.derivative_C]
    exact hW (by simp [hda, hdb])
  have hdeg_sum_pos : 1 ≤ a.natDegree + b.natDegree := by omega
  have hterm : ∀ {p q : Polynomial K}, p ≠ 0 → q ≠ 0 →
      (Polynomial.derivative p * q).natDegree ≤ a.natDegree + b.natDegree - 1 →
      True := fun _ _ _ => trivial
  clear hterm
  have hd1 : (Polynomial.derivative a * b).natDegree ≤ a.natDegree + b.natDegree - 1 := by
    by_cases hda : Polynomial.derivative a = 0
    · simp [hda]
    · have ha_nz : a.natDegree ≠ 0 := by
        intro hz
        obtain ⟨ca, hca⟩ := Polynomial.natDegree_eq_zero.mp hz
        exact hda (by rw [← hca, Polynomial.derivative_C])
      rw [Polynomial.natDegree_mul hda hb0]
      have hlt := Polynomial.natDegree_derivative_lt ha_nz
      omega
  have hd2 : (a * Polynomial.derivative b).natDegree ≤ a.natDegree + b.natDegree - 1 := by
    by_cases hdb : Polynomial.derivative b = 0
    · simp [hdb]
    · have hb_nz : b.natDegree ≠ 0 := by
        intro hz
        obtain ⟨cb, hcb⟩ := Polynomial.natDegree_eq_zero.mp hz
        exact hdb (by rw [← hcb, Polynomial.derivative_C])
      rw [Polynomial.natDegree_mul ha0 hdb]
      have hlt := Polynomial.natDegree_derivative_lt hb_nz
      omega
  have hW_deg : W.natDegree + 1 ≤ a.natDegree + b.natDegree := by
    have hsub := Polynomial.natDegree_sub_le (a * Polynomial.derivative b)
      (Polynomial.derivative a * b)
    have hmax :
        max (a * Polynomial.derivative b).natDegree (Polynomial.derivative a * b).natDegree ≤
          a.natDegree + b.natDegree - 1 := max_le hd2 hd1
    dsimp [W]
    omega
  have hga_le : ga.natDegree ≤ a.natDegree := Polynomial.natDegree_le_of_dvd hga1 ha0
  have hgb_le : gb.natDegree ≤ b.natDegree := Polynomial.natDegree_le_of_dvd hgb1 hb0
  have hgc_le : gc.natDegree ≤ c.natDegree := Polynomial.natDegree_le_of_dvd hgc1 hc0
  omega

/-! ## 3. Krawędzie Domina Warunkowego (`abc`, `GRH`, `Hilbert–Pólya`, `Skolem`) -/

/-- Jawny predykat efektywnej hipotezy `abc` o wykładniku wymiernym `p / q` i stałej `K`:
`c^q < K^q · rad(a·b·c)^p` dla każdej względnie pierwszej trójki `a + b = c`.
Zdefiniowany wyłącznie jako `Prop` — nie jest zakładany jako aksjomat. -/
def HipotezaAbcWykladnik (p q K : ℕ) : Prop :=
  ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
    c ^ q < K ^ q * (radykal (a * b * c)) ^ p

/-- **Krawędź `abc → Fermat`:** efektywna hipoteza `abc` dla wykładnika `7 / 6`
(`ε = 1 / 6`) natychmiast ogranicza wykładnik i wielkość rozwiązań `x^n + y^n = z^n`. -/
theorem krawedz_abc_do_fermata {K : ℕ}
    (habc : HipotezaAbcWykladnik 7 6 K)
    {x y z n : ℕ} (hx : 0 < x) (hy : 0 < y) (hz : 2 ≤ z) (hn : 4 ≤ n)
    (hcop : Nat.Coprime x y) (hflt : x ^ n + y ^ n = z ^ n) :
    z ^ (6 * n - 21) < K ^ 6 ∧ z ^ 3 < K ^ 6 := by
  have hxpow_pos : 0 < x ^ n := pow_pos hx n
  have hypow_pos : 0 < y ^ n := pow_pos hy n
  have hcop_pow : Nat.Coprime (x ^ n) (y ^ n) := hcop.pow n n
  have hmain := habc (x ^ n) (y ^ n) (z ^ n) hxpow_pos hypow_pos hflt hcop_pow
  have hrad : radykal (x ^ n * y ^ n * z ^ n) ≤ x * y * z :=
    radykal_poteg_iloczynu_le (m := n) (n := n) (k := n) hx.ne' hy.ne' (by omega)
  have hxz_pow : x ^ n < z ^ n := by rw [← hflt]; exact Nat.lt_add_of_pos_right hypow_pos
  have hyz_pow : y ^ n < z ^ n := by rw [← hflt]; exact Nat.lt_add_of_pos_left hxpow_pos
  have hn_pos : 0 < n := by omega
  have hxz : x ≤ z := Nat.le_of_lt ((Nat.pow_lt_pow_iff_left hn_pos.ne').mp hxz_pow)
  have hyz : y ≤ z := Nat.le_of_lt ((Nat.pow_lt_pow_iff_left hn_pos.ne').mp hyz_pow)
  have hxyz : x * y * z ≤ z ^ 3 := by
    calc
      x * y * z ≤ z * z * z := Nat.mul_le_mul_right z (Nat.mul_le_mul hxz hyz)
      _ = z ^ 3 := by ring
  have hrad_pow : radykal (x ^ n * y ^ n * z ^ n) ^ 7 ≤ z ^ 21 := by
    calc
      radykal (x ^ n * y ^ n * z ^ n) ^ 7 ≤ (x * y * z) ^ 7 := Nat.pow_le_pow_left hrad 7
      _ ≤ (z ^ 3) ^ 7 := Nat.pow_le_pow_left hxyz 7
      _ = z ^ 21 := by ring
  have hlt_full : z ^ (6 * n) < K ^ 6 * z ^ 21 := by
    calc
      z ^ (6 * n) = (z ^ n) ^ 6 := by ring
      _ < K ^ 6 * (radykal (x ^ n * y ^ n * z ^ n)) ^ 7 := hmain
      _ ≤ K ^ 6 * z ^ 21 := Nat.mul_le_mul_left (K ^ 6) hrad_pow
  have hsplit : z ^ (6 * n) = z ^ (6 * n - 21) * z ^ 21 := by
    rw [← pow_add, show 6 * n - 21 + 21 = 6 * n by omega]
  rw [hsplit] at hlt_full
  have hz21_pos : 0 < z ^ 21 := pow_pos (by omega) 21
  have h1 : z ^ (6 * n - 21) < K ^ 6 := Nat.lt_of_mul_lt_mul_right hlt_full
  have hpow3_le : z ^ 3 ≤ z ^ (6 * n - 21) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  exact ⟨h1, lt_of_le_of_lt hpow3_le h1⟩

/-- **Krawędź `abc → Pillai–Catalan`:** efektywna hipoteza `abc` dla wykładnika `6 / 5`
(`ε = 1 / 5`) ogranicza rozwiązania `y^n + c = x^m` dla wszystkich `m, n ≥ 3`. -/
theorem krawedz_abc_do_pillai_catalana {K : ℕ}
    (habc : HipotezaAbcWykladnik 6 5 K)
    {x y c m n : ℕ} (hx : 0 < x) (hy : 0 < y) (hc : 0 < c)
    (hm : 3 ≤ m) (hn : 3 ≤ n)
    (hcop : Nat.Coprime (y ^ n) c) (heq : y ^ n + c = x ^ m) :
    x ^ m < K ^ 5 * c ^ 6 ∧ y ^ n < K ^ 5 * c ^ 6 := by
  have hypow_pos : 0 < y ^ n := pow_pos hy n
  have hmain := habc (y ^ n) c (x ^ m) hypow_pos hc heq hcop
  have hrad : radykal (y ^ n * c * x ^ m) ≤ y * c * x :=
    radykal_potega_srodek_le (m := n) (k := m) hy.ne' hc.ne' hx.ne'
  have hy_lt_xm_full : y ^ n < x ^ m := by
    rw [← heq]
    exact Nat.lt_add_of_pos_right hc
  have hy3_le : y ^ 3 ≤ y ^ n := Nat.pow_le_pow_right hy hn
  have hy_lt_xm : y ^ 3 ≤ x ^ m := le_trans hy3_le hy_lt_xm_full.le
  have hy6_le : y ^ 6 ≤ (x ^ m) ^ 2 := by
    calc
      y ^ 6 = (y ^ 3) ^ 2 := by ring
      _ ≤ (x ^ m) ^ 2 := Nat.pow_le_pow_left hy_lt_xm 2
  have hx3_le : x ^ 3 ≤ x ^ m := Nat.pow_le_pow_right hx hm
  have hx6_le : x ^ 6 ≤ (x ^ m) ^ 2 := by
    calc
      x ^ 6 = (x ^ 3) ^ 2 := by ring
      _ ≤ (x ^ m) ^ 2 := Nat.pow_le_pow_left hx3_le 2
  have hrad6 : radykal (y ^ n * c * x ^ m) ^ 6 ≤ (x ^ m) ^ 4 * c ^ 6 := by
    calc
      radykal (y ^ n * c * x ^ m) ^ 6 ≤ (y * c * x) ^ 6 := Nat.pow_le_pow_left hrad 6
      _ = y ^ 6 * x ^ 6 * c ^ 6 := by ring
      _ ≤ (x ^ m) ^ 2 * (x ^ m) ^ 2 * c ^ 6 :=
        Nat.mul_le_mul_right (c ^ 6) (Nat.mul_le_mul hy6_le hx6_le)
      _ = (x ^ m) ^ 4 * c ^ 6 := by ring
  have hlt : (x ^ m) ^ 5 < (K ^ 5 * c ^ 6) * (x ^ m) ^ 4 := by
    calc
      (x ^ m) ^ 5 < K ^ 5 * radykal (y ^ n * c * x ^ m) ^ 6 := hmain
      _ ≤ K ^ 5 * ((x ^ m) ^ 4 * c ^ 6) := Nat.mul_le_mul_left (K ^ 5) hrad6
      _ = (K ^ 5 * c ^ 6) * (x ^ m) ^ 4 := by ring
  rw [show (x ^ m) ^ 5 = x ^ m * (x ^ m) ^ 4 by ring] at hlt
  have hx_bound : x ^ m < K ^ 5 * c ^ 6 := Nat.lt_of_mul_lt_mul_right hlt
  exact ⟨hx_bound, lt_of_lt_of_le hy_lt_xm_full hx_bound.le⟩

/-- **Krawędź `abc → Hipoteza Halla`:** efektywna hipoteza `abc` dla wykładnika `10 / 9`
daje jawną separację kwadratu i sześcianu `|x² - y³| = d` w obu kierunkach. -/
theorem krawedz_abc_do_halla {K : ℕ}
    (habc : HipotezaAbcWykladnik 10 9 K)
    {x y d : ℕ} (hx : 0 < x) (hy : 0 < y) (hd : 0 < d) :
    (Nat.Coprime (y ^ 3) d → y ^ 3 + d = x ^ 2 → x < K ^ 9 * d ^ 10) ∧
    (Nat.Coprime (x ^ 2) d → x ^ 2 + d = y ^ 3 → y ^ 2 < K ^ 9 * d ^ 10) := by
  constructor
  · intro hcop heq
    have hmain := habc (y ^ 3) d (x ^ 2) (pow_pos hy 3) hd heq hcop
    have hrad : radykal (y ^ 3 * d * x ^ 2) ≤ y * d * x :=
      radykal_potega_srodek_le (m := 3) (k := 2) hy.ne' hd.ne' hx.ne'
    have hy3_le : y ^ 3 ≤ x ^ 2 := by rw [← heq]; exact Nat.le_add_right _ _
    have hy_le_x : y ≤ x := by
      by_contra hxy
      have h1 : x < y := lt_of_not_ge hxy
      have h2 : x ^ 2 < y ^ 2 := Nat.pow_lt_pow_left h1 (by norm_num)
      have h3 : y ^ 2 ≤ y ^ 3 := Nat.pow_le_pow_right hy (by omega)
      exact Nat.not_lt_of_ge hy3_le (lt_of_lt_of_le h2 h3)
    have hy10_le : y ^ 10 ≤ x ^ 7 := by
      calc
        y ^ 10 = (y ^ 3) ^ 3 * y := by ring
        _ ≤ (x ^ 2) ^ 3 * x := Nat.mul_le_mul (Nat.pow_le_pow_left hy3_le 3) hy_le_x
        _ = x ^ 7 := by ring
    have hrad10 : radykal (y ^ 3 * d * x ^ 2) ^ 10 ≤ x ^ 17 * d ^ 10 := by
      calc
        radykal (y ^ 3 * d * x ^ 2) ^ 10 ≤ (y * d * x) ^ 10 := Nat.pow_le_pow_left hrad 10
        _ = y ^ 10 * x ^ 10 * d ^ 10 := by ring
        _ ≤ x ^ 7 * x ^ 10 * d ^ 10 :=
          Nat.mul_le_mul_right (d ^ 10) (Nat.mul_le_mul_right (x ^ 10) hy10_le)
        _ = x ^ 17 * d ^ 10 := by ring
    have hlt : x ^ 18 < (K ^ 9 * d ^ 10) * x ^ 17 := by
      calc
        x ^ 18 = (x ^ 2) ^ 9 := by ring
        _ < K ^ 9 * radykal (y ^ 3 * d * x ^ 2) ^ 10 := hmain
        _ ≤ K ^ 9 * (x ^ 17 * d ^ 10) := Nat.mul_le_mul_left (K ^ 9) hrad10
        _ = (K ^ 9 * d ^ 10) * x ^ 17 := by ring
    rw [show x ^ 18 = x * x ^ 17 by ring] at hlt
    exact Nat.lt_of_mul_lt_mul_right hlt
  · intro hcop heq
    have hmain := habc (x ^ 2) d (y ^ 3) (pow_pos hx 2) hd heq hcop
    have hrad : radykal (x ^ 2 * d * y ^ 3) ≤ x * d * y :=
      radykal_potega_srodek_le (m := 2) (k := 3) hx.ne' hd.ne' hy.ne'
    have hx2_le : x ^ 2 ≤ y ^ 3 := by rw [← heq]; exact Nat.le_add_right _ _
    have hx10_le : x ^ 10 ≤ y ^ 15 := by
      calc
        x ^ 10 = (x ^ 2) ^ 5 := by ring
        _ ≤ (y ^ 3) ^ 5 := Nat.pow_le_pow_left hx2_le 5
        _ = y ^ 15 := by ring
    have hrad10 : radykal (x ^ 2 * d * y ^ 3) ^ 10 ≤ y ^ 25 * d ^ 10 := by
      calc
        radykal (x ^ 2 * d * y ^ 3) ^ 10 ≤ (x * d * y) ^ 10 := Nat.pow_le_pow_left hrad 10
        _ = x ^ 10 * y ^ 10 * d ^ 10 := by ring
        _ ≤ y ^ 15 * y ^ 10 * d ^ 10 :=
          Nat.mul_le_mul_right (d ^ 10) (Nat.mul_le_mul_right (y ^ 10) hx10_le)
        _ = y ^ 25 * d ^ 10 := by ring
    have hlt : y ^ 27 < (K ^ 9 * d ^ 10) * y ^ 25 := by
      calc
        y ^ 27 = (y ^ 3) ^ 9 := by ring
        _ < K ^ 9 * radykal (x ^ 2 * d * y ^ 3) ^ 10 := hmain
        _ ≤ K ^ 9 * (y ^ 25 * d ^ 10) := Nat.mul_le_mul_left (K ^ 9) hrad10
        _ = (K ^ 9 * d ^ 10) * y ^ 25 := by ring
    rw [show y ^ 27 = y ^ 2 * y ^ 25 by ring] at hlt
    exact Nat.lt_of_mul_lt_mul_right hlt

/-- Predykat Uogólnionej Hipotezy Riemanna dla wszystkich prymitywnych funkcji `L(s, χ)` Dirichleta.
Zdefiniowany wyłącznie jako `Prop` (nie jest zakładany jako aksjomat). Warunek `χ.IsPrimitive`
wyklucza nieprymitywne trywialne charaktery (np. `N = 2, χ = 1`), dla których czynnik Eulera
`(1 - 2^(-s))` generuje pozakrytyczne zera na osi urojonej `Re s = 0`. -/
def UogolnionaHipotezaRiemannaDirichlet : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N),
    χ.IsPrimitive →
    ∀ (s : ℂ),
      DirichletCharacter.LFunction χ s = 0 →
      (¬ ∃ n : ℕ, s = -2 * (n + 1)) →
      (N ≠ 1 → ¬ ∃ n : ℕ, s = -2 * n - 1) →
      (N ≠ 1 → s ≠ 0) →
      s ≠ 1 → s.re = 1 / 2

/-- **Krawędź `GRH → RH`:** oficjalna `RiemannHypothesis` z Mathlib wynika w jednym kroku
z `UogolnionaHipotezaRiemannaDirichlet` przez podstawienie prymitywnego charakteru `N = 1` i `χ = 1`. -/
theorem krawedz_grh_do_klasycznej_rh
    (hgrh : UogolnionaHipotezaRiemannaDirichlet) : RiemannHypothesis := by
  intro s hzeta htriv hne1
  have hL : DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) s = 0 := by
    rw [DirichletCharacter.LFunction_modOne_eq]
    exact hzeta
  exact hgrh 1 (1 : DirichletCharacter ℂ 1) DirichletCharacter.isPrimitive_one_level_one s hL htriv
    (fun h => False.elim (h rfl)) (fun h => False.elim (h rfl)) hne1

/-- **Krawędź spektralna Hilberta–Pólyi:** wartość własna `E` macierzy hermitowskiej
(`Hᵀ = H*`) ma `E.im = 0`, skąd `s = ½ + i·E` leży na prostej krytycznej `Re s = ½`. -/
theorem krawedz_hilbert_polya_spektralna {n : ℕ}
    (H : Fin n → Fin n → ℂ) (hH : ∀ i j, H j i = star (H i j))
    (ψ : Fin n → ℂ) (hψ : ∑ i : Fin n, ‖ψ i‖ ^ 2 ≠ 0)
    (E : ℂ) (heig : ∀ i, (∑ j : Fin n, H i j * ψ j) = E * ψ i) :
    E.im = 0 ∧ (1 / 2 + Complex.I * E).re = 1 / 2 := by
  let S : ℂ := ∑ i : Fin n, star (ψ i) * ∑ j : Fin n, H i j * ψ j
  let N : ℂ := ((∑ i : Fin n, ‖ψ i‖ ^ 2 : ℝ) : ℂ)
  have hnorm_sum : ∑ i : Fin n, star (ψ i) * ψ i = N := by
    dsimp [N]
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hS_eq : S = E * N := by
    dsimp [S]
    calc
      ∑ i : Fin n, star (ψ i) * ∑ j : Fin n, H i j * ψ j
        = ∑ i : Fin n, star (ψ i) * (E * ψ i) :=
          Finset.sum_congr rfl (fun i _ => by rw [heig i])
      _ = E * ∑ i : Fin n, star (ψ i) * ψ i := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun i _ => by ring)
      _ = E * N := by rw [hnorm_sum]
  have hS_star : star S = S := by
    dsimp [S]
    simp only [Complex.star_def, map_sum, map_mul]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have hHij : H j i = (starRingEnd ℂ) (H i j) := by
      simpa only [Complex.star_def] using hH i j
    rw [Complex.conj_conj (ψ i), hHij]
    ring
  have hE_star : star E * N = E * N := by
    have hN_star : star N = N := by
      dsimp [N]
      exact Complex.conj_ofReal _
    calc
      star E * N = star E * star N := by rw [hN_star]
      _ = star N * star E := mul_comm _ _
      _ = star (E * N) := (star_mul E N).symm
      _ = star S := by rw [hS_eq]
      _ = S := hS_star
      _ = E * N := hS_eq
  have hN_ne : N ≠ 0 := by
    dsimp [N]
    exact Complex.ofReal_ne_zero.mpr hψ
  have hE_conj : star E = E := mul_right_cancel₀ hN_ne hE_star
  have him : E.im = 0 := by
    have h := congrArg Complex.im hE_conj
    simp only [Complex.star_def, Complex.conj_im] at h
    linarith
  refine ⟨him, ?_⟩
  simp [him]

/-- Jeden krok pętli liniowej dla rekurencji 2. rzędu `u_{n+2} = c₀ u_n + c₁ u_{n+1}`. -/
def krokPetliRekurencyjnej (c₀ c₁ : ℤ) (st : ℤ × ℤ) : ℤ × ℤ :=
  (st.2, c₀ * st.1 + c₁ * st.2)

/-- **Krawędź `Skolem ↔ Pętla programistyczna`:** iteracja kroku liniowej pętli
generuje kolejne wyrazy ciągu rekurencyjnego. -/
theorem krawedz_skolem_macierz_rekurencja (c₀ c₁ : ℤ) (u : ℕ → ℤ)
    (hrec : ∀ k, u (k + 2) = c₀ * u k + c₁ * u (k + 1)) (n : ℕ) :
    (krokPetliRekurencyjnej c₀ c₁)^[n] (u 0, u 1) = (u n, u (n + 1)) := by
  induction n with
  | zero => rfl
  | succ k ih =>
      rw [Function.iterate_succ_apply', ih]
      unfold krokPetliRekurencyjnej
      simp only [hrec k]

/-- **Krawędź rozstrzygalności problemu Skolema:** efektywna granica `B` na indeksy zer
redukuje nieskończone pytanie „czy ciąg (lub pętla) trafi w zero” do skończonej pętli
sprawdzającej `n ≤ B`. -/
theorem krawedz_skolem_rozstrzygalnosc_petli {u : ℕ → ℤ} {B : ℕ}
    (hB : ∀ n, u n = 0 → n ≤ B) :
    (∃ n : ℕ, u n = 0) ↔ ∃ n ∈ Finset.range (B + 1), u n = 0 := by
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨n, Finset.mem_range.mpr (Nat.lt_succ_of_le (hB n hn)), hn⟩
  · rintro ⟨n, _, hn⟩
    exact ⟨n, hn⟩

/-! ## 4. Twierdzenia mostowe spinające Księgi I–VIII (`0 sorry`) -/

/-- **Most I → VI:** ułamek pączkowania `1/5` na kardioidzie Mandelbrota 3D
(`TorusFraktalHolonomia`) pokrywa się dokładnie z punktem wymuszonym stałej struktury
subtelnej `j(1/5) = 148176/25` (`SilnikFizyczny`). -/
theorem most_holonomia_jedna_piata_do_j288 :
    let delta_s := TorusFraktalHolonomia.kardioidaNormKw (1 / 6) -
      TorusFraktalHolonomia.kardioidaNormKw 0
    let delta_t := TorusFraktalHolonomia.kardioidaNormKw (1 / 2) -
      TorusFraktalHolonomia.kardioidaNormKw 0
    delta_s / (delta_s + delta_t) = 1 / 5 ∧
    Real.sin (Real.pi / 6) ^ 2 /
      (Real.sin (Real.pi / 6) ^ 2 + Real.sin (Real.pi / 2) ^ 2) = 1 / 5 ∧
    SilnikFizyczny.jModularny (1 / 5) = 148176 / 25 := by
  have h1 := TorusFraktalHolonomia.kardioida_holonomii_jedna_piata
  have h2 := SilnikFizyczny.lancuch_wymuszony_jedna_piata_j
  exact ⟨h1.2.2, h2.1, h2.2.2⟩

/-- **Most II → III (Hipoteza Riemanna Weila nad `𝔽_p`):** dla każdej nieparzystej liczby
pierwszej `p` wiąże ograniczenie Hassego `a_p² ≤ 4p`, postać wymierną dzety krzywej
`y² = x³ − x`, zbieżny szereg analityczny i leżenie wszystkich zer na prostej `Re s = ½`. -/
theorem most_weil_fp_pelna_hipoteza_riemanna (p : ℕ) [hp : Fact p.Prime] (hodd : p ≠ 2) :
    RHObwarzanek.ap p ^ 2 ≤ 4 * (p : ℤ) ∧
    FrobeniusPunktyDzeta.curveZeta p =
      (1 - PowerSeries.C (RHObwarzanek.ap p : ℂ) * PowerSeries.X +
          PowerSeries.C (p : ℂ) * PowerSeries.X ^ 2) *
        ((1 - PowerSeries.X) * (1 - PowerSeries.C (p : ℂ) * PowerSeries.X))⁻¹ ∧
    (∀ {u : ℂ}, ‖u‖ < (p : ℝ)⁻¹ →
      HasSum (fun n => PowerSeries.coeff n (FrobeniusPunktyDzeta.curveZeta p) * u ^ n)
        (FrobeniusAnalityka.analyticZeta p u)) ∧
    (∀ {s : ℂ}, FrobeniusAnalityka.Regular p (FrobeniusAnalityka.sParameter p s) →
      FrobeniusAnalityka.zetaS p s = 0 → s.re = 1 / 2) := by
  refine ⟨RHObwarzanek.hasse_bound hodd,
    FrobeniusDzetaKrzywej.curveZeta_eq_rational p hodd, ?_, ?_⟩
  · intro u hu
    exact FrobeniusSzeregZbiezny.curveZeta_coeff_hasSum_analytic p hodd hu
  · intro s hreg hz
    exact FrobeniusAnalityka.zetaS_zero_re p hodd hreg hz

/-- **Most IV → V:** samodualny punkt stały lustra (`c = s`), podwójny obieg spinora
na rzucie Hopfa `S³ → S²` oraz niezmienniczość interwału Minkowskiego pod `SL(2,ℂ)`
spotykają się w jednej trójce faktów bezwarunkowych. -/
theorem most_lustro_spinor_stozek_lorentza :
    (∀ c s : ℝ, 0 ≤ c → 0 ≤ s →
      ((∀ x : Fin 4 → ℝ, JednoLustro.torus c s x →
        JednoLustro.torus c s (JednoLustro.Pz.mulVec x)) ↔ c = s)) ∧
    (∀ x1 y1 x2 y2 : ℝ,
      have s3 := x1 ^ 2 + y1 ^ 2 + x2 ^ 2 + y2 ^ 2
      have hx := 2 * (x1 * x2 + y1 * y2)
      have hy := 2 * (x1 * y2 - y1 * x2)
      have hz := x1 ^ 2 + y1 ^ 2 - (x2 ^ 2 + y2 ^ 2)
      hx ^ 2 + hy ^ 2 + hz ^ 2 = s3 ^ 2 ∧ - -x1 = x1) ∧
    (∀ A X : Matrix (Fin 2) (Fin 2) ℂ,
      A.det = 1 → (A * X * A.conjTranspose).det = X.det) := by
  refine ⟨fun c s hc hs => JednoLustro.zamiana_faz_punkt_staly hc hs, ?_,
    JednoLustro.det_lorentz⟩
  intro x1 y1 x2 y2
  have hsp := TorusFraktalHolonomia.podwojny_obieg_spinora_hopf x1 y1 x2 y2
  exact ⟨hsp.1, hsp.2.2.1⟩

/-- **Most IV + VI → VII (Atomy i Tablica Mendelejewa):** rzut Focka pędów na sferę Hopfa
`S³`, liczba orbitali `n²`, zakaz Pauliego, pojemności powłok `2n²`, okresy Madelunga
`[2, 8, 8, 18, 18, 32, 32]` oraz liczby atomowe gazów szlachetnych do `118` (Og). -/
theorem most_s3_fock_pauli_mendelejew_118 :
    (∀ (p : ℝ × ℝ × ℝ) (p0 : ℝ), p0 ≠ 0 →
      let u := AtomyMendelejew.rzutFockaS3 p p0
      u.1 ^ 2 + u.2.1 ^ 2 + u.2.2.1 ^ 2 + u.2.2.2 ^ 2 = 1) ∧
    (∀ n : ℕ, AtomyMendelejew.pojemnoscPowloki n = 2 * n ^ 2) ∧
    AtomyMendelejew.dlugosciOkresow = [2, 8, 8, 18, 18, 32, 32] ∧
    AtomyMendelejew.sumyCzesciowe 0 AtomyMendelejew.dlugosciOkresow =
      [2, 10, 18, 36, 54, 86, 118] := by
  refine ⟨AtomyMendelejew.rzutFocka_lezy_na_S3, AtomyMendelejew.pojemnoscPowloki_eq_2n_kw,
    AtomyMendelejew.dlugosci_okresow_mendelejewa,
    AtomyMendelejew.liczby_atomowe_gazow_szlachetnych⟩

/-- **Most V → VIII (Grawitacja, czarne dziury i kosmologia):** odwracalny krok Verleta,
przekładnia zegarów `exp(-Φ)`, cień Yilmaza większy niż Einsteina (`2e > 3√3`),
stożki rzeki Painlevégo–Gullstranda oraz składanie redshiftu `1 + z`. -/
theorem most_zegar_cien_rzeka_redshift :
    (∀ (dt : ℝ) (F : ℝ → ℝ) (q p : ℝ),
      SilnikFizyczny.krokVerleta (-dt) F (SilnikFizyczny.krokVerleta dt F (q, p)) = (q, p)) ∧
    (∀ Φ₁ Φ₂ : ℝ,
      SilnikFizyczny.tempoZegara (Φ₁ + Φ₂) =
        SilnikFizyczny.tempoZegara Φ₁ * SilnikFizyczny.tempoZegara Φ₂) ∧
    (∀ rs r : ℝ, 0 < rs → 0 < r →
      Real.exp 1 * rs ≤ SilnikFizyczny.parametrZderzeniaYilmaza rs r ∧
        3 * Real.sqrt 3 < 2 * Real.exp 1) ∧
    (∀ Φ₁ Φ₂ Φ₃ : ℝ,
      SilnikFizyczny.jedynkaPlusZ Φ₁ Φ₂ * SilnikFizyczny.jedynkaPlusZ Φ₂ Φ₃ =
        SilnikFizyczny.jedynkaPlusZ Φ₁ Φ₃) := by
  refine ⟨SilnikFizyczny.krokVerleta_odwracalnosc, ?_,
    SilnikFizyczny.cien_yilmaza_wiekszy_od_einsteina,
    SilnikFizyczny.kosmologiczny_redshift_skladanie⟩
  intro Φ₁ Φ₂
  exact (SilnikFizyczny.przekladnia_zegarow_wykladnicza Φ₁ Φ₂).1

/-! ## 5. Jawny Most Przejścia: Od Czystej Matematyki do Fizyki (`0 sorry`) -/

/-- **Most M⟹F 1 (Zwarcie okręgu kwantuje pęd):** jednokrotna faza `exp(i·k·L) = 1`
na zwartym okręgu długości `L` wymusza dyskretną drabinę liczb falowych `k·L = 2πn`. -/
theorem przejscie_mat_fiz_zwarcie_kwantuje_ped (k L : ℝ) :
    Complex.exp (Complex.I * ((k : ℂ) * (L : ℂ))) = 1 ↔
      ∃ n : ℤ, k * L = 2 * Real.pi * (n : ℝ) := by
  rw [Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have hmul :
        Complex.I * ((k : ℂ) * (L : ℂ)) =
          Complex.I * ((2 * Real.pi * (n : ℝ) : ℝ) : ℂ) := by
      rw [hn]
      push_cast
      ring
    have hEq := mul_left_cancel₀ Complex.I_ne_zero hmul
    exact_mod_cast hEq
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have hc : ((k * L : ℝ) : ℂ) = ((2 * Real.pi * (n : ℝ) : ℝ) : ℂ) := by
      exact_mod_cast hn
    calc
      Complex.I * ((k : ℂ) * (L : ℂ)) = ((k * L : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      _ = ((2 * Real.pi * (n : ℝ) : ℝ) : ℂ) * Complex.I := by rw [hc]
      _ = (n : ℂ) * (2 * ↑Real.pi * Complex.I) := by push_cast; ring

/-- Stan zlokalizowany w jednym punkcie `x₀` dyskretnej tarczy `ZMod N`. -/
def stanLokalny {N : ℕ} (x₀ x : ZMod N) : ℂ :=
  if x = x₀ then 1 else 0

/-- **Most M⟹F 2 (Algebra tarczy Weyla ⟹ nieoznaczoność):** stan skupiony w jednym
punkcie `x₀` jest znormalizowany do `1`, ale jego transformata Fouriera ma stały moduł `1`
w każdym charakterze pędu `χ` (maksymalne rozmycie w bazie pędów). -/
theorem przejscie_mat_fiz_lokalizacja_rozmywa_ped {N : ℕ} [NeZero N]
    (χ : ZMod N → ℂ) (hχ : ∀ x, ‖χ x‖ = 1) (x₀ : ZMod N) :
    (∑ x : ZMod N, ‖stanLokalny x₀ x‖ ^ 2) = 1 ∧
    DodatekE_Atlas.fourierChar χ (stanLokalny x₀) = χ (-x₀) ∧
    ‖DodatekE_Atlas.fourierChar χ (stanLokalny x₀)‖ = 1 := by
  have hnorm_sum : (∑ x : ZMod N, ‖stanLokalny x₀ x‖ ^ 2) = 1 := by
    have hterm :
        ∀ x : ZMod N, ‖stanLokalny x₀ x‖ ^ 2 = if x = x₀ then (1 : ℝ) else 0 := by
      intro x
      unfold stanLokalny
      split_ifs <;> simp
    simp_rw [hterm]
    simp
  have hfour : DodatekE_Atlas.fourierChar χ (stanLokalny x₀) = χ (-x₀) := by
    unfold DodatekE_Atlas.fourierChar stanLokalny
    simp
  refine ⟨hnorm_sum, hfour, ?_⟩
  rw [hfour]
  exact hχ (-x₀)

/-- Czterowektor `(t, x, y, z)` ze sfery dwóch faz `(z₁, z₂) ∈ ℂ²`. -/
noncomputable def czterowektorFaz (z₁ z₂ : ℂ) : ℝ × ℝ × ℝ × ℝ :=
  (Complex.normSq z₁ + Complex.normSq z₂,
   2 * (z₁ * star z₂).re,
   2 * (z₁ * star z₂).im,
   Complex.normSq z₁ - Complex.normSq z₂)

/-- **Most M⟹F 3 (Dwie fazy ℂ² ⟹ stożek światła 3+1D i cechowanie U(1)):**
z dowolnej pary liczb zespolonych `(z₁, z₂)` powstaje nieujemny czterowektor zerowy
`t² − x² − y² − z² = 0`, ślepy na wspólną fazę `‖u‖ = 1` (włókno Hopfa). -/
theorem przejscie_mat_fiz_fazy_tworza_stozek_swiatla (z₁ z₂ u : ℂ) (hu : ‖u‖ = 1) :
    let v := czterowektorFaz z₁ z₂
    0 ≤ v.1 ∧
    v.1 ^ 2 - v.2.1 ^ 2 - v.2.2.1 ^ 2 - v.2.2.2 ^ 2 = 0 ∧
    czterowektorFaz (u * z₁) (u * z₂) = czterowektorFaz z₁ z₂ := by
  dsimp only
  unfold czterowektorFaz
  have hpos : 0 ≤ Complex.normSq z₁ + Complex.normSq z₂ :=
    add_nonneg (Complex.normSq_nonneg z₁) (Complex.normSq_nonneg z₂)
  have hcone :
      (Complex.normSq z₁ + Complex.normSq z₂) ^ 2 - (2 * (z₁ * star z₂).re) ^ 2 -
          (2 * (z₁ * star z₂).im) ^ 2 -
          (Complex.normSq z₁ - Complex.normSq z₂) ^ 2 = 0 := by
    simp only [Complex.normSq_apply, mul_re, mul_im, Complex.star_def,
      Complex.conj_re, Complex.conj_im]
    ring
  have hu_ns : Complex.normSq u = 1 := by
    rw [Complex.normSq_eq_norm_sq, hu, one_pow]
  have hmul_u : (u * z₁) * star (u * z₂) = z₁ * star z₂ := by
    have hus : u * star u = (Complex.normSq u : ℂ) := by
      simpa only [Complex.star_def] using Complex.mul_conj u
    calc
      (u * z₁) * star (u * z₂) = (u * star u) * (z₁ * star z₂) := by
        rw [star_mul]; ring
      _ = (Complex.normSq u : ℂ) * (z₁ * star z₂) := by rw [hus]
      _ = z₁ * star z₂ := by rw [hu_ns, Complex.ofReal_one, one_mul]
  refine ⟨hpos, hcone, ?_⟩
  rw [Complex.normSq_mul u z₁, Complex.normSq_mul u z₂, hu_ns, one_mul, one_mul, hmul_u]

/-- **Most M⟹F 4 (Redukcja Warstwy B ⟹ Warstwy C GPE):** dla relacji dyspersji
`ω² − k² = μ²` przy `μ > 0, ω > 0`, energia kinetyczna `ω − μ` pokrywa się z pędem
`k² / (2μ)` z jednoznacznym, małym błędem rzędu `k⁴ / (8μ³)`. -/
theorem przejscie_warstwa_b_do_warstwy_c_dyspersja (μ k ω : ℝ)
    (hμ : 0 < μ) (hω : 0 < ω) (hdisp : ω ^ 2 - k ^ 2 = μ ^ 2) :
    μ ≤ ω ∧
    ω - μ = k ^ 2 / (ω + μ) ∧
    0 ≤ k ^ 2 / (2 * μ) - (ω - μ) ∧
    k ^ 2 / (2 * μ) - (ω - μ) ≤ k ^ 4 / (8 * μ ^ 3) := by
  have hsum_pos : 0 < ω + μ := add_pos hω hμ
  have hsq : μ ^ 2 ≤ ω ^ 2 := by nlinarith [sq_nonneg k]
  have hmul : 0 ≤ (ω - μ) * (ω + μ) := by nlinarith
  have hle : μ ≤ ω := by
    by_contra hlt
    have hneg : ω - μ < 0 := by linarith
    have hprod_neg : (ω - μ) * (ω + μ) < 0 := mul_neg_of_neg_of_pos hneg hsum_pos
    linarith
  have hkin : ω - μ = k ^ 2 / (ω + μ) := by
    field_simp [hsum_pos.ne']
    linarith [hdisp]
  have hdiff : k ^ 2 / (2 * μ) - (ω - μ) = k ^ 4 / (2 * μ * (ω + μ) ^ 2) := by
    rw [hkin]
    field_simp [hμ.ne', hsum_pos.ne']
    linear_combination k ^ 2 * hdisp
  have hnonneg : 0 ≤ k ^ 2 / (2 * μ) - (ω - μ) := by
    rw [hdiff]
    positivity
  have hden : 8 * μ ^ 3 ≤ 2 * μ * (ω + μ) ^ 2 := by
    have h2 : 2 * μ ≤ ω + μ := by linarith
    have h2sq : (2 * μ) ^ 2 ≤ (ω + μ) ^ 2 := by nlinarith
    nlinarith
  have hbound : k ^ 2 / (2 * μ) - (ω - μ) ≤ k ^ 4 / (8 * μ ^ 3) := by
    rw [hdiff]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) hden
  exact ⟨hle, hkin, hnonneg, hbound⟩

end LekcjaModulo.GrafPokrycWynikan

open LekcjaModulo.GrafPokrycWynikan in
section
#print axioms radykal_dvd
#print axioms radykal_le
#print axioms radykal_poteg_iloczynu_le
#print axioms filtr_trojka_reyssata
#print axioms pochodnaArytm_prime
#print axioms pochodnaArytm_mul
#print axioms pochodnaArytm_brak_addytywnosci
#print axioms mason_stothers_wielomiany
#print axioms krawedz_abc_do_fermata
#print axioms krawedz_abc_do_pillai_catalana
#print axioms krawedz_abc_do_halla
#print axioms krawedz_grh_do_klasycznej_rh
#print axioms krawedz_hilbert_polya_spektralna
#print axioms krawedz_skolem_macierz_rekurencja
#print axioms krawedz_skolem_rozstrzygalnosc_petli
#print axioms most_holonomia_jedna_piata_do_j288
#print axioms most_weil_fp_pelna_hipoteza_riemanna
#print axioms most_lustro_spinor_stozek_lorentza
#print axioms most_s3_fock_pauli_mendelejew_118
#print axioms most_zegar_cien_rzeka_redshift
#print axioms przejscie_mat_fiz_zwarcie_kwantuje_ped
#print axioms przejscie_mat_fiz_lokalizacja_rozmywa_ped
#print axioms przejscie_mat_fiz_fazy_tworza_stozek_swiatla
#print axioms przejscie_warstwa_b_do_warstwy_c_dyspersja
end
