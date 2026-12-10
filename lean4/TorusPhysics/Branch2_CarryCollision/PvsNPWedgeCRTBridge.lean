/-
Copyright (c) 2026 Szymon Fiedorowicz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Szymon Fiedorowicz
-/
import Mathlib.LinearAlgebra.Matrix.Permanent
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Basic.Real.Basic
import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.Ring

/-!
# Korytarz Milenijny `P vs NP` — Twierdzenie Pośrednie w Języku Oscylacji `x = nT + r` (`0 sorry`)

Formalizacja w czystym Lean 4 + Mathlib (bez własnych aksjomatów, struktur ani `sorryAx`):
- **Atrybucja i wkład autorski:** Klasyczne filary poniżej pochodzą odpowiednio od **Pólyi (1913)**
  (przeszkoda znakowo-wagowa `3 × 3` między permanentem a wyznacznikiem), **CRT / Rabina (1979)**
  (`2^k` pierwiastków jedności modulo `N`), **Mandersa–Adlemana (1978)** (NP-zupełność progu
  `x ≤ B ∧ x² ≡ a mod N`) oraz **Valianta (1979)** (`VP` vs `VNP`). **Naszym autorskim wkładem**
  jest ujednolicenie tych barier pod wspólną geometrią pierwotnej oscylacji `x = nT + r` i klina
  orientacji `Ω` (klasa `P` jako dynamiczne kasowanie faz `±1` / bezprzeniesieniowe rzuty CRT
  vs klasa `NP` jako sprzężenie lokalnej fazy na torusie z globalnym progiem nawinięć `x ≤ B`)
  oraz ich pełna, konstruktywna formalizacja w jednym spójnym module Lean 4.
1. **Część A — Klin (`det`) vs Permanent oraz przeszkoda wymiarowa Pólyi (`2 × 2` vs `3 × 3`):**
   - Dla wymiaru `2 × 2` pojedyncze odwrócenie fazy w rogu `(0, 1)` sprowadza `Matrix.permanent`
     dokładnie do naszego klina `Matrix.det`.
   - Dla wymiaru `3 × 3` (nad dowolnym pierścieniem przemiennym `R` o `2 ≠ 0`, w tym `ℝ` i `ℂ`)
     **nie istnieje żadna** macierz wag fazowych `S : Matrix (Fin 3) (Fin 3) R`, dla której
     `A.permanent = (Matrix.of fun i j => S i j * A i j).det` zachodzi dla wszystkich macierzy `A`.
2. **Część B — Eksplozja `2^k` arkuszy na bezprzeniesieniowym torusie CRT:**
   - Dla dowolnego iloczynu `N = primes.prod` parami różnych nieparzystych liczb pierwszych
     (`primes.length = k`), zbiór pierwiastków jedynki `{x : ZMod N // x ^ 2 = 1}` ma dokładnie
     moc `2 ^ k` (izomorficzny z hipersześcianem spinowym `{±1}^k`), z czego `2 ^ k - 2` stanowią
     nietrywialne siodła w `[2, N - 2]`, z których każde wydobywa nietrywialny dzielnik właściwy
     `1 < Nat.gcd (x.val - 1) N < N`.
3. **Część C — Obligatoryjny most redukcyjny (`Prop → Prop`): bisekcja `O(log N)` po progu obiegów `B`:**
   - Obliczalne wyszukiwanie binarne `bisekcjaProguCRT` na wyroczni progu Mandersa–Adlemana
     (`∃ x ≤ B, 2 ≤ x ∧ x ≤ N - 2 ∧ x ^ 2 % N = 1`) w co najwyżej `steps` zapytaniach
     (`N - 4 < 2 ^ steps`) wyznacza najmniejszy nietrywialny arkusz `x₀` i rozkłada `N`.
   - **Precyzja złożonościowa:** przy ustalonej fazie jednostkowej `a = 1` bisekcja po liczniku `B`
     redukuje do `O(log N)` zapytań wyroczni problem **faktoryzacji całkowitoliczbowej (`NP ∩ co-NP`)**,
     natomiast ogólna kongruencja `∃ x ≤ B, x² ≡ a (mod N)` dla dowolnego `a` osiąga pełną
     **NP-zupełność** Mandersa–Adlemana (1978).
-/

namespace LekcjaModulo.KorytarzPvsNP

private lemma perm_fin_two {R : Type} [CommRing R] (A : Matrix (Fin 2) (Fin 2) R) :
    A.permanent = A 0 0 * A 1 1 + A 0 1 * A 1 0 := by
  rw [Matrix.permanent, ← Equiv.Perm.decomposeFin.symm.sum_comp,
    Fintype.sum_prod_type, Fin.sum_univ_two]
  simp [Fin.prod_univ_two, Fin.isValue]
  ring

private lemma perm_fin_three {R : Type} [CommRing R] (A : Matrix (Fin 3) (Fin 3) R) :
    A.permanent =
      A 0 0 * A 1 1 * A 2 2 + A 0 0 * A 1 2 * A 2 1 +
      A 0 1 * A 1 0 * A 2 2 + A 0 1 * A 1 2 * A 2 0 +
      A 0 2 * A 1 0 * A 2 1 + A 0 2 * A 1 1 * A 2 0 := by
  rw [Matrix.permanent, ← Equiv.Perm.decomposeFin.symm.sum_comp,
    Fintype.sum_prod_type, Fin.sum_univ_three]
  simp only [← Equiv.Perm.decomposeFin.symm.sum_comp, Fintype.sum_prod_type,
    Fin.sum_univ_two, Fin.sum_univ_one, Fin.prod_univ_three]
  have e1 : (Equiv.Perm.decomposeFin.symm ((0 : Fin 3), Equiv.swap (0 : Fin 2) 1)) 2 = 1 := by
    decide
  have e2 : (Equiv.swap (0 : Fin 3) 1) 2 = 2 := by decide
  have e3 : (Equiv.Perm.decomposeFin.symm ((1 : Fin 3), Equiv.swap (0 : Fin 2) 1)) 2 = 0 := by
    decide
  have e4 : (Equiv.Perm.decomposeFin.symm ((2 : Fin 3), Equiv.swap (0 : Fin 2) 1)) 2 = 1 := by
    decide
  have e5 : (Equiv.swap (0 : Fin 3) 2) 1 = 1 := by decide
  simp [Equiv.Perm.decomposeFin_symm_apply_zero, e1, e2, e3, e4, e5]
  ring

/-- **Twierdzenie A (Czyste kasowanie klina w `2 × 2` vs Przeszkoda Pólyi w `3 × 3`):**
1. Dla `2 × 2` zmiana znaku w `(0, 1)` utożsamia `permanent` z `det`.
2. Nad dowolnym pierścieniem przemiennym `R` (`2 ≠ 0`) żadna macierz `S : Matrix (Fin 3) (Fin 3) R`
   nie sprowadza `permanent` macierzy `3 × 3` do wyznacznika macierzy ważonej przez `S`. -/
theorem polya_klin_2x2_vs_przeszkoda_3x3 {R : Type} [CommRing R] (h2 : (2 : R) ≠ 0) :
    (∀ A : Matrix (Fin 2) (Fin 2) R,
      A.permanent =
        (Matrix.of fun i j : Fin 2 => (if i = 0 ∧ j = 1 then (-1 : R) else 1) * A i j).det) ∧
    (∀ S : Matrix (Fin 3) (Fin 3) R,
      ¬ ∀ A : Matrix (Fin 3) (Fin 3) R,
          A.permanent = (Matrix.of fun i j : Fin 3 => S i j * A i j).det) := by
  refine ⟨?_, ?_⟩
  · intro A
    rw [perm_fin_two, Matrix.det_fin_two]
    simp only [Matrix.of_apply, Fin.isValue, Fin.reduceEq, and_self, ↓reduceIte,
      and_false, and_true]
    ring
  · intro S h
    let P_id : Matrix (Fin 3) (Fin 3) R := !![1, 0, 0; 0, 1, 0; 0, 0, 1]
    let P_01 : Matrix (Fin 3) (Fin 3) R := !![0, 1, 0; 1, 0, 0; 0, 0, 1]
    let P_12 : Matrix (Fin 3) (Fin 3) R := !![1, 0, 0; 0, 0, 1; 0, 1, 0]
    let P_02 : Matrix (Fin 3) (Fin 3) R := !![0, 0, 1; 0, 1, 0; 1, 0, 0]
    let P_c1 : Matrix (Fin 3) (Fin 3) R := !![0, 1, 0; 0, 0, 1; 1, 0, 0]
    let P_c2 : Matrix (Fin 3) (Fin 3) R := !![0, 0, 1; 1, 0, 0; 0, 1, 0]
    have hid := h P_id
    have h01 := h P_01
    have h12 := h P_12
    have h02 := h P_02
    have hc1 := h P_c1
    have hc2 := h P_c2
    simp only [P_id, P_01, P_12, P_02, P_c1, P_c2, perm_fin_three, Matrix.det_fin_three,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, mul_zero, mul_one, zero_mul, add_zero,
      zero_add, sub_zero, zero_sub] at hid h01 h12 h02 hc1 hc2
    have hpos :
        (S 0 0 * S 1 1 * S 2 2) * (S 0 1 * S 1 2 * S 2 0) * (S 0 2 * S 1 0 * S 2 1) = 1 := by
      rw [← hid, ← hc1, ← hc2]
      ring
    have hneg :
        (-(S 0 1 * S 1 0 * S 2 2)) * (-(S 0 0 * S 1 2 * S 2 1)) * (-(S 0 2 * S 1 1 * S 2 0)) =
          1 := by
      rw [← h01, ← h12, ← h02]
      ring
    have hsum : (2 : R) = 0 := by
      calc
        (2 : R) = 1 + 1 := by ring
        _ = (S 0 0 * S 1 1 * S 2 2) * (S 0 1 * S 1 2 * S 2 0) * (S 0 2 * S 1 0 * S 2 1) +
            (-(S 0 1 * S 1 0 * S 2 2)) * (-(S 0 0 * S 1 2 * S 2 1)) *
              (-(S 0 2 * S 1 1 * S 2 0)) := by rw [hpos, hneg]
        _ = 0 := by ring
    exact h2 hsum

private lemma prod_pos_of_primes :
    ∀ (ps : List ℕ), (∀ q ∈ ps, q.Prime) → 0 < ps.prod
  | [], _ => by simp
  | q :: qs, hq => by
    have hq0 : 0 < q := (hq q (by simp)).pos
    have hqs : 0 < qs.prod := prod_pos_of_primes qs (fun r hr => hq r (by simp [hr]))
    rw [List.prod_cons]
    exact Nat.mul_pos hq0 hqs

private lemma prod_ge_nine_of_odd_primes :
    ∀ (ps : List ℕ), 2 ≤ ps.length → (∀ q ∈ ps, q.Prime ∧ q ≠ 2) → 9 ≤ ps.prod
  | [], hlen, _ => by simp at hlen
  | [p], hlen, _ => by simp at hlen
  | p :: q :: qs, _, hodd => by
    have hp : p.Prime ∧ p ≠ 2 := hodd p (by simp)
    have hq : q.Prime ∧ q ≠ 2 := hodd q (by simp)
    have hp3 : 3 ≤ p := by have := hp.1.two_le; omega
    have hq3 : 3 ≤ q := by have := hq.1.two_le; omega
    have hqs_pos : 1 ≤ qs.prod := prod_pos_of_primes qs (fun r hr => (hodd r (by simp [hr])).1)
    have hq_prod : 3 ≤ q * qs.prod := by nlinarith
    rw [List.prod_cons, List.prod_cons]
    nlinarith

private lemma coprime_prod_of_nodup_primes :
    ∀ {p : ℕ} {ps : List ℕ},
      p.Prime → p ∉ ps → (∀ q ∈ ps, q.Prime) → Nat.Coprime p ps.prod
  | p, [], _, _, _ => by simp
  | p, q :: qs, hp, hnot, hps => by
    have hne : p ≠ q := fun heq => hnot (by simp [heq])
    have hq : q.Prime := hps q (by simp)
    have hnot' : p ∉ qs := fun h => hnot (by simp [h])
    have hcp_q : Nat.Coprime p q := (hp.coprime_iff_not_dvd).mpr fun hdvd =>
      hne ((Nat.prime_dvd_prime_iff_eq hp hq).mp hdvd)
    have hcp_qs : Nat.Coprime p qs.prod :=
      coprime_prod_of_nodup_primes hp hnot' (fun r hr => hps r (by simp [hr]))
    rw [List.prod_cons]
    exact hcp_q.mul_right hcp_qs

private lemma card_sq_eq_one_mul {m n : ℕ} (hcop : Nat.Coprime m n) :
    Nat.card {x : ZMod (m * n) // x ^ 2 = 1} =
      Nat.card {y : ZMod m // y ^ 2 = 1} * Nat.card {z : ZMod n // z ^ 2 = 1} := by
  let e := ZMod.chineseRemainder hcop
  have hbij : {x : ZMod (m * n) // x ^ 2 = 1} ≃
      {y : ZMod m // y ^ 2 = 1} × {z : ZMod n // z ^ 2 = 1} :=
    { toFun := fun ⟨x, hx⟩ =>
        ⟨⟨(e x).1, by
            have h : e x ^ 2 = (1, 1) := by
              rw [← map_pow, hx, map_one]
              rfl
            exact congrArg Prod.fst h⟩,
         ⟨(e x).2, by
            have h : e x ^ 2 = (1, 1) := by
              rw [← map_pow, hx, map_one]
              rfl
            exact congrArg Prod.snd h⟩⟩
      invFun := fun ⟨⟨y, hy⟩, ⟨z, hz⟩⟩ =>
        ⟨e.symm (y, z), by
          apply e.injective
          rw [map_pow, map_one, RingEquiv.apply_symm_apply]
          ext
          · exact hy
          · exact hz⟩
      left_inv := fun ⟨x, _⟩ => by ext1; exact e.symm_apply_apply x
      right_inv := fun ⟨⟨y, _⟩, ⟨z, _⟩⟩ => by
        have h := e.apply_symm_apply (y, z)
        ext
        · exact congrArg Prod.fst h
        · exact congrArg Prod.snd h }
  rw [Nat.card_congr hbij, Nat.card_prod]

private lemma card_sq_eq_one_prime (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    Nat.card {x : ZMod p // x ^ 2 = 1} = 2 := by
  have hp : p.Prime := Fact.out
  have h1m1 : (1 : ZMod p) ≠ -1 := by
    intro heq
    have h2z : (2 : ZMod p) = 0 := by
      calc
        (2 : ZMod p) = 1 - (-1) := by ring
        _ = 0 := by rw [← heq, sub_self]
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h2z
    rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h1 | rfl
    · exact hp.ne_one h1
    · exact hp2 rfl
  have hchar : ∀ x : ZMod p, x ^ 2 = 1 ↔ (x = 1 ∨ x = -1) := by
    intro x
    have hfac : x ^ 2 - 1 = (x - 1) * (x + 1) := by ring
    constructor
    · intro hx
      have h0 : (x - 1) * (x + 1) = 0 := by rw [← hfac, hx, sub_self]
      rcases mul_eq_zero.mp h0 with h | h
      · exact Or.inl (sub_eq_zero.mp h)
      · exact Or.inr (eq_neg_of_add_eq_zero_left h)
    · rintro (rfl | rfl) <;> ring
  classical
  let e : {x : ZMod p // x ^ 2 = 1} ≃ Bool :=
    { toFun := fun ⟨x, _⟩ => decide (x = 1)
      invFun := fun b => if b then ⟨1, by ring⟩ else ⟨-1, by ring⟩
      left_inv := by
        rintro ⟨x, hx⟩
        rcases (hchar x).mp hx with rfl | rfl
        · simp
        · simp [h1m1.symm]
      right_inv := by
        intro b
        cases b
        · simp [h1m1.symm]
        · simp }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_bool]

private lemma card_sq_eq_one_prod :
    ∀ (ps : List ℕ) (N : ℕ),
      N = ps.prod → ps.Nodup → (∀ q ∈ ps, q.Prime ∧ q ≠ 2) →
      Nat.card {x : ZMod N // x ^ 2 = 1} = 2 ^ ps.length
  | [], N, hN, _, _ => by
    rw [List.prod_nil] at hN
    subst hN
    let e : {x : ZMod 1 // x ^ 2 = 1} ≃ Unit :=
      { toFun := fun _ => ()
        invFun := fun _ => ⟨1, by ring⟩
        left_inv := fun ⟨_, _⟩ => by ext1; exact Subsingleton.elim _ _
        right_inv := fun () => rfl }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_unit, List.length_nil, pow_zero]
  | p :: ps, N, hN, hnd, hodd => by
    subst hN
    have hp_info : p.Prime ∧ p ≠ 2 := hodd p (by simp)
    have hps_odd : ∀ q ∈ ps, q.Prime ∧ q ≠ 2 := fun q hq => hodd q (by simp [hq])
    have hnd_list := List.nodup_cons.mp hnd
    have hp_not_mem : p ∉ ps := hnd_list.1
    have hps_nd : ps.Nodup := hnd_list.2
    have hcop : Nat.Coprime p ps.prod :=
      coprime_prod_of_nodup_primes hp_info.1 hp_not_mem (fun q hq => (hps_odd q hq).1)
    have : Fact p.Prime := ⟨hp_info.1⟩
    rw [List.prod_cons, card_sq_eq_one_mul hcop,
      card_sq_eq_one_prime p hp_info.2,
      card_sq_eq_one_prod ps ps.prod rfl hps_nd hps_odd,
      List.length_cons, pow_succ']

private lemma sq_mod_one_dvd_pred_succ {x N : ℕ} (hx : 2 ≤ x)
    (hmod : x ^ 2 % N = 1) : N ∣ (x - 1) * (x + 1) := by
  have heq : (x - 1) * (x + 1) + 1 = x ^ 2 := by
    calc
      (x - 1) * (x + 1) + 1 = (x - 1) * x + (x - 1) + 1 := by ring
      _ = (x - 1) * x + x := by omega
      _ = ((x - 1) + 1) * x := by ring
      _ = x * x := by rw [Nat.sub_add_cancel (by omega)]
      _ = x ^ 2 := by ring
  have hmod_div : x ^ 2 % N + N * (x ^ 2 / N) = x ^ 2 := Nat.mod_add_div (x ^ 2) N
  rw [hmod] at hmod_div
  refine ⟨x ^ 2 / N, ?_⟩
  omega

/-- **Twierdzenie B (Hipersześcian `2^k` na wieży CRT i siodła faktoryzacji):**
Dla iloczynu `N = primes.prod` dowolnych `k` parami różnych nieparzystych liczb pierwszych:
1. Równanie fazowe `x² ≡ 1 (mod N)` ma dokładnie `2 ^ primes.length` rozwiązań na torusie `ZMod N`.
2. Gdy `2 ≤ primes.length` (`N ≥ 9`), mamy `2 ^ primes.length - 2 ≥ 2` nietrywialne siodła
   (w tym świadek `x ≠ 1 ∧ x ≠ -1`), z których każde leży w `[2, N - 2]` i faktoryzuje `N`. -/
theorem crt_hiperszescian_2_do_k_i_siodla_faktoryzacji
    (primes : List ℕ) (N : ℕ) [NeZero N] (hN : N = primes.prod)
    (hnd : primes.Nodup) (hodd : ∀ p ∈ primes, p.Prime ∧ p ≠ 2) :
    Fintype.card {x : ZMod N // x ^ 2 = 1} = 2 ^ primes.length ∧
    (2 ≤ primes.length →
      Fintype.card {x : ZMod N // x ^ 2 = 1 ∧ x ≠ 1 ∧ x ≠ -1} = 2 ^ primes.length - 2 ∧
      (∃ x : ZMod N, x ^ 2 = 1 ∧ x ≠ 1 ∧ x ≠ -1) ∧
      ∀ x : ZMod N, x ^ 2 = 1 → x ≠ 1 → x ≠ -1 →
        2 ≤ x.val ∧ x.val ≤ N - 2 ∧ x.val ^ 2 % N = 1 ∧
        1 < Nat.gcd (x.val - 1) N ∧ Nat.gcd (x.val - 1) N < N ∧ Nat.gcd (x.val - 1) N ∣ N) := by
  have hcard : Fintype.card {x : ZMod N // x ^ 2 = 1} = 2 ^ primes.length := by
    rw [← Nat.card_eq_fintype_card]
    exact card_sq_eq_one_prod primes N hN hnd hodd
  refine ⟨hcard, ?_⟩
  intro hlen
  have hN9 : 9 ≤ N := hN ▸ prod_ge_nine_of_odd_primes primes hlen hodd
  have h1m1 : (1 : ZMod N) ≠ -1 := by
    intro heq
    have h2z : (2 : ZMod N) = 0 := by
      calc
        (2 : ZMod N) = 1 - (-1) := by ring
        _ = 0 := by rw [← heq, sub_self]
    have hdvd : N ∣ 2 := (ZMod.natCast_eq_zero_iff 2 N).mp h2z
    have hle2 : N ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
    omega
  have hcard_nontriv :
      Fintype.card {x : ZMod N // x ^ 2 = 1 ∧ x ≠ 1 ∧ x ≠ -1} = 2 ^ primes.length - 2 := by
    classical
    let S := {x : ZMod N // x ^ 2 = 1}
    let xpos : S := ⟨1, by ring⟩
    let xneg : S := ⟨-1, by ring⟩
    have hne : xpos ≠ xneg := fun h => h1m1 (congrArg Subtype.val h)
    let fS := Finset.univ (α := S)
    let fSub := (fS.erase xpos).erase xneg
    have hxpos_mem : xpos ∈ fS := Finset.mem_univ _
    have hxneg_mem : xneg ∈ fS.erase xpos := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩
    have hfSub_card : fSub.card = 2 ^ primes.length - 2 := by
      rw [Finset.card_erase_of_mem hxneg_mem, Finset.card_erase_of_mem hxpos_mem,
        Finset.card_univ]
      change Fintype.card {x : ZMod N // x ^ 2 = 1} - 1 - 1 = 2 ^ primes.length - 2
      rw [hcard]
      omega
    let e : {x : ZMod N // x ^ 2 = 1 ∧ x ≠ 1 ∧ x ≠ -1} ≃ {y : S // y ∈ fSub} :=
      { toFun := fun ⟨x, hx, hn1, hnm1⟩ =>
          ⟨⟨x, hx⟩, by
            simp only [fSub, Finset.mem_erase, fS, Finset.mem_univ, and_true]
            exact ⟨fun h => hnm1 (congrArg Subtype.val h), fun h => hn1 (congrArg Subtype.val h)⟩⟩
        invFun := fun ⟨⟨x, hx⟩, hmem⟩ =>
          ⟨x, hx,
            fun h1 => by
              simp only [fSub, Finset.mem_erase] at hmem
              exact hmem.2.1 (Subtype.ext h1),
            fun hm1 => by
              simp only [fSub, Finset.mem_erase] at hmem
              exact hmem.1 (Subtype.ext hm1)⟩
        left_inv := fun ⟨_, _, _, _⟩ => rfl
        right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
    rw [Fintype.card_congr e, Fintype.card_coe, hfSub_card]
  have hpow4 : 4 ≤ 2 ^ primes.length := by
    calc
      4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ primes.length := Nat.pow_le_pow_right (by norm_num) hlen
  have hex_nontriv : ∃ x : ZMod N, x ^ 2 = 1 ∧ x ≠ 1 ∧ x ≠ -1 := by
    have hpos : 0 < Fintype.card {x : ZMod N // x ^ 2 = 1 ∧ x ≠ 1 ∧ x ≠ -1} := by omega
    rcases Fintype.card_pos_iff.mp hpos with ⟨x⟩
    exact ⟨x.val, x.property⟩
  refine ⟨hcard_nontriv, hex_nontriv, ?_⟩
  intro x hx hn1 hnm1
  have hx_lt : x.val < N := ZMod.val_lt x
  have h10 : (1 : ZMod N) ≠ 0 := by
    intro h1
    have hd : N ∣ 1 := (ZMod.natCast_eq_zero_iff 1 N).mp (by simpa using h1)
    have hle1 : N ≤ 1 := Nat.le_of_dvd (by norm_num) hd
    omega
  have hx_ne0 : x.val ≠ 0 := by
    intro h0
    have hz : x = 0 := by
      rw [← ZMod.natCast_zmod_val x, h0, Nat.cast_zero]
    rw [hz, zero_pow (by norm_num : 2 ≠ 0)] at hx
    exact h10 hx.symm
  have hx_ne1 : x.val ≠ 1 := by
    intro h1
    have ho : x = 1 := by
      rw [← ZMod.natCast_zmod_val x, h1, Nat.cast_one]
    exact hn1 ho
  have hx_ne_Nm1 : x.val ≠ N - 1 := by
    intro hnm
    have hcast : x = -1 := by
      rw [← ZMod.natCast_zmod_val x, hnm]
      have hNm1 : ((N - 1 : ℕ) : ZMod N) + 1 = 0 := by
        have hsub : N - 1 + 1 = N := by omega
        calc
          ((N - 1 : ℕ) : ZMod N) + 1 = ((N - 1 + 1 : ℕ) : ZMod N) := by push_cast; rfl
          _ = (N : ZMod N) := by rw [hsub]
          _ = 0 := ZMod.natCast_self N
      exact eq_neg_of_add_eq_zero_left hNm1
    exact hnm1 hcast
  have h2le : 2 ≤ x.val := by omega
  have hleNm2 : x.val ≤ N - 2 := by omega
  have hcast_sq : ((x.val ^ 2 : ℕ) : ZMod N) = ((1 : ℕ) : ZMod N) := by
    push_cast
    rw [ZMod.natCast_zmod_val, hx]
  have hmod1 : x.val ^ 2 % N = 1 := by
    have hmod_eq := (ZMod.natCast_eq_natCast_iff' (x.val ^ 2) 1 N).mp hcast_sq
    simpa [Nat.mod_eq_of_lt (by omega : 1 < N)] using hmod_eq
  have hdvd : N ∣ (x.val - 1) * (x.val + 1) :=
    sq_mod_one_dvd_pred_succ h2le hmod1
  have hn_dvd1 : ¬ (N ∣ x.val - 1) :=
    Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  have hn_dvd2 : ¬ (N ∣ x.val + 1) :=
    Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  have hdvd_N : Nat.gcd (x.val - 1) N ∣ N := Nat.gcd_dvd_right (x.val - 1) N
  have hgcd_lt : Nat.gcd (x.val - 1) N < N := by
    by_contra hge
    have hle : Nat.gcd (x.val - 1) N ≤ N := Nat.le_of_dvd (by omega) hdvd_N
    have heq : Nat.gcd (x.val - 1) N = N := le_antisymm hle (le_of_not_gt hge)
    have hNdvd : N ∣ x.val - 1 := by
      calc
        N = Nat.gcd (x.val - 1) N := heq.symm
        _ ∣ x.val - 1 := Nat.gcd_dvd_left (x.val - 1) N
    exact hn_dvd1 hNdvd
  have hgcd_gt1 : 1 < Nat.gcd (x.val - 1) N := by
    by_contra hle1
    have hpos : 0 < Nat.gcd (x.val - 1) N := Nat.gcd_pos_of_pos_right (x.val - 1) (by omega)
    have heq1 : Nat.gcd (x.val - 1) N = 1 := by omega
    have hcop : Nat.Coprime N (x.val - 1) := Nat.coprime_comm.mp heq1
    exact hn_dvd2 (hcop.dvd_of_dvd_mul_left hdvd)
  exact ⟨h2le, hleNm2, hmod1, hgcd_gt1, hgcd_lt, hdvd_N⟩

/-- Obliczalna bisekcja na wyroczni progu przeniesień Mandersa–Adlemana
(bez prywatnych definicji pomocniczych, dla równości definicyjnej w `Spec.lean`). -/
def bisekcjaProguCRT (oracle : ℕ → Bool) (lo hi steps : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ)
    (fun _ hi => hi)
    (fun _ ih lo hi =>
      let mid := (lo + hi) / 2
      if oracle mid then ih lo mid else ih (mid + 1) hi)
    steps lo hi

theorem bisekcjaProguCRT_znajduje_minimum
    (P : ℕ → Prop) (oracle : ℕ → Bool)
    (horacle : ∀ B : ℕ, oracle B = true ↔ ∃ x : ℕ, x ≤ B ∧ P x) :
    ∀ (steps lo hi : ℕ),
      lo ≤ hi →
      hi - lo < 2 ^ steps →
      (∀ x < lo, ¬ P x) →
      (∃ x ≤ hi, P x) →
      let x₀ := bisekcjaProguCRT oracle lo hi steps
      lo ≤ x₀ ∧ x₀ ≤ hi ∧ P x₀ ∧ (∀ y < x₀, ¬ P y) := by
  intro steps
  induction steps with
  | zero =>
    intro lo hi hle hspan hnone hex
    simp only [pow_zero] at hspan
    have heq : lo = hi := by omega
    subst heq
    rcases hex with ⟨x, hxle, hPx⟩
    have hxeq : x = lo := le_antisymm hxle (not_lt.mp fun hlt => hnone x hlt hPx)
    subst hxeq
    exact ⟨le_rfl, le_rfl, hPx, hnone⟩
  | succ s ih =>
    intro lo hi hle hspan hnone hex
    change (let mid := (lo + hi) / 2
      let x₀ := if oracle mid then bisekcjaProguCRT oracle lo mid s
        else bisekcjaProguCRT oracle (mid + 1) hi s
      lo ≤ x₀ ∧ x₀ ≤ hi ∧ P x₀ ∧ (∀ y < x₀, ¬ P y))
    dsimp only
    set mid := (lo + hi) / 2
    have hlo_mid : lo ≤ mid := by omega
    by_cases ho : oracle mid = true
    · simp only [ho, ↓reduceIte]
      have hex_mid : ∃ x ≤ mid, P x := (horacle mid).mp ho
      have hspan_l : mid - lo < 2 ^ s := by
        have : 2 ^ (s + 1) = 2 * 2 ^ s := by ring
        omega
      rcases ih lo mid hlo_mid hspan_l hnone hex_mid with ⟨h1, h2, h3, h4⟩
      exact ⟨h1, le_trans h2 (by omega), h3, h4⟩
    · simp only [ho]
      have hno_mid : ¬ ∃ x ≤ mid, P x := fun h => ho ((horacle mid).mpr h)
      have hnone_r : ∀ x < mid + 1, ¬ P x := fun x hx hPx => hno_mid ⟨x, by omega, hPx⟩
      rcases hex with ⟨w, hw_hi, hPw⟩
      have hw_gt : mid < w := not_le.mp fun hle_m => hno_mid ⟨w, hle_m, hPw⟩
      have hmid1_le : mid + 1 ≤ hi := by omega
      have hspan_r : hi - (mid + 1) < 2 ^ s := by
        have : 2 ^ (s + 1) = 2 * 2 ^ s := by ring
        omega
      rcases ih (mid + 1) hi hmid1_le hspan_r hnone_r ⟨w, hw_hi, hPw⟩ with ⟨h1, h2, h3, h4⟩
      exact ⟨le_trans hlo_mid (le_trans (Nat.le_succ mid) h1), h2, h3, h4⟩

/-- **Twierdzenie C (`Prop → Prop`: Bisekcja Progu Mandersa–Adlemana Faktoryzuje `N`):**
Dla iloczynu `N = primes.prod` różnych nieparzystych liczb pierwszych (`k ≥ 2`) wyrocznia progu
`2 ≤ x ≤ B ∧ x² ≡ 1 (mod N)` wyznacza w `steps` zapytaniach (`N - 4 < 2^steps`) minimum `x₀ | N`. -/
theorem most_progu_mandersa_adlemana_faktoryzuje_crt
    (primes : List ℕ) (N : ℕ) [NeZero N] (hN : N = primes.prod)
    (hnd : primes.Nodup) (hodd : ∀ p ∈ primes, p.Prime ∧ p ≠ 2) (hlen : 2 ≤ primes.length)
    (steps : ℕ) (hsteps : N - 4 < 2 ^ steps)
    (oracle : ℕ → Bool)
    (horacle : ∀ B : ℕ, oracle B = true ↔ ∃ x : ℕ, x ≤ B ∧ 2 ≤ x ∧ x ≤ N - 2 ∧ x ^ 2 % N = 1) :
    let x₀ := bisekcjaProguCRT oracle 2 (N - 2) steps
    let d := Nat.gcd (x₀ - 1) N
    2 ≤ x₀ ∧ x₀ ≤ N - 2 ∧ x₀ ^ 2 % N = 1 ∧
    (∀ y < x₀, ¬ (2 ≤ y ∧ y ≤ N - 2 ∧ y ^ 2 % N = 1)) ∧
    1 < d ∧ d < N ∧ d ∣ N := by
  have hcrt := (crt_hiperszescian_2_do_k_i_siodla_faktoryzacji primes N hN hnd hodd).2 hlen
  rcases hcrt with ⟨_, ⟨x, hx, hn1, hnm1⟩, hsat⟩
  rcases hsat x hx hn1 hnm1 with ⟨h2x, hxN, hxsq, _, _, _⟩
  have hN9 : 9 ≤ N := hN ▸ prod_ge_nine_of_odd_primes primes hlen hodd
  have hle : 2 ≤ N - 2 := by omega
  have hspan : (N - 2) - 2 < 2 ^ steps := by omega
  have hnone : ∀ y < 2, ¬ (2 ≤ y ∧ y ≤ N - 2 ∧ y ^ 2 % N = 1) := by
    intro y hy ⟨h2y, _, _⟩
    omega
  have hbis := bisekcjaProguCRT_znajduje_minimum
    (fun y => 2 ≤ y ∧ y ≤ N - 2 ∧ y ^ 2 % N = 1) oracle horacle
    steps 2 (N - 2) hle hspan hnone ⟨x.val, hxN, h2x, hxN, hxsq⟩
  rcases hbis with ⟨h2x0, hx0N, ⟨_, _, hmod0⟩, hmin⟩
  set x₀ := bisekcjaProguCRT oracle 2 (N - 2) steps
  have hdvd0 : N ∣ (x₀ - 1) * (x₀ + 1) :=
    sq_mod_one_dvd_pred_succ h2x0 hmod0
  have hn_dvd1 : ¬ (N ∣ x₀ - 1) := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  have hn_dvd2 : ¬ (N ∣ x₀ + 1) := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  have hdvd_N : Nat.gcd (x₀ - 1) N ∣ N := Nat.gcd_dvd_right (x₀ - 1) N
  have hgcd_lt : Nat.gcd (x₀ - 1) N < N := by
    by_contra hge
    have hleN : Nat.gcd (x₀ - 1) N ≤ N := Nat.le_of_dvd (by omega) hdvd_N
    have heq : Nat.gcd (x₀ - 1) N = N := le_antisymm hleN (le_of_not_gt hge)
    have hNdvd : N ∣ x₀ - 1 := by
      calc
        N = Nat.gcd (x₀ - 1) N := heq.symm
        _ ∣ x₀ - 1 := Nat.gcd_dvd_left (x₀ - 1) N
    exact hn_dvd1 hNdvd
  have hgcd_gt1 : 1 < Nat.gcd (x₀ - 1) N := by
    by_contra hle1
    have hpos : 0 < Nat.gcd (x₀ - 1) N := Nat.gcd_pos_of_pos_right (x₀ - 1) (by omega)
    have heq1 : Nat.gcd (x₀ - 1) N = 1 := by omega
    have hcop : Nat.Coprime N (x₀ - 1) := Nat.coprime_comm.mp heq1
    exact hn_dvd2 (hcop.dvd_of_dvd_mul_left hdvd0)
  exact ⟨h2x0, hx0N, hmod0, hmin, hgcd_gt1, hgcd_lt, hdvd_N⟩

/-- Jawna `7 × 7` projekcja wyznacznikowa Greneta reprezentująca dokładnie permanent macierzy `3 × 3`
nad dowolnym pierścieniem przemiennym `R` (`det(projekcjaGrenetaDet7Perm3 A) = perm(A)`). Pokazuje dokładny
zakres przeszkody Pólyi: brak stałych mnożników znakowych `3 × 3`, natomiast istnieje ogólne
zanurzenie wyznacznikowe wymiaru `7` (Grenet 2011 / Alper–Bogart–Velasco 2015). -/
def projekcjaGrenetaDet7Perm3 {R : Type} [CommRing R] (A : Matrix (Fin 3) (Fin 3) R) :
    Matrix (Fin 7) (Fin 7) R := ![
  ![0, -A 0 0, -A 0 1, -A 0 2, 0, 0, 0],
  ![0, 1, 0, 0, -A 1 1, -A 1 2, 0],
  ![0, 0, 1, 0, -A 1 0, 0, -A 1 2],
  ![0, 0, 0, 1, 0, -A 1 0, -A 1 1],
  ![A 2 2, 0, 0, 0, 1, 0, 0],
  ![A 2 1, 0, 0, 0, 0, 1, 0],
  ![A 2 0, 0, 0, 0, 0, 0, 1]
]

/-- Bezwarunkowa równość `det(projekcjaGrenetaDet7Perm3 A) = A.permanent` dla dowolnej macierzy
`A : Matrix (Fin 3) (Fin 3) R` nad dowolnym pierścieniem przemiennym `R` (dowód przez jawny
rozklad Gaussa `L * M` sprowadzający podmacierz `6 × 6` do macierzy górnotrójkątnej o śladzie `1`). -/
theorem grenet_perm3_jako_wyznacznik_7x7 {R : Type} [CommRing R]
    (A : Matrix (Fin 3) (Fin 3) R) :
    (projekcjaGrenetaDet7Perm3 A).det = A.permanent := by
  let L : Matrix (Fin 7) (Fin 7) R := ![
    ![1, A 0 0, A 0 1, A 0 2, A 0 0 * A 1 1 + A 0 1 * A 1 0,
      A 0 0 * A 1 2 + A 0 2 * A 1 0, A 0 1 * A 1 2 + A 0 2 * A 1 1],
    ![0, 1, 0, 0, 0, 0, 0],
    ![0, 0, 1, 0, 0, 0, 0],
    ![0, 0, 0, 1, 0, 0, 0],
    ![0, 0, 0, 0, 1, 0, 0],
    ![0, 0, 0, 0, 0, 1, 0],
    ![0, 0, 0, 0, 0, 0, 1]
  ]
  have hL_ut : L.IsUpperTriangular := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [L]
  have hL_det : L.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular hL_ut]
    simp [L, Fin.prod_univ_succ]
  have hdet_mul : (projekcjaGrenetaDet7Perm3 A).det = (L * projekcjaGrenetaDet7Perm3 A).det := by
    rw [Matrix.det_mul, hL_det, one_mul]
  let P := L * projekcjaGrenetaDet7Perm3 A
  have hP00 : P 0 0 =
      A 0 0 * A 1 1 * A 2 2 + A 0 0 * A 1 2 * A 2 1 +
      A 0 1 * A 1 0 * A 2 2 + A 0 1 * A 1 2 * A 2 0 +
      A 0 2 * A 1 0 * A 2 1 + A 0 2 * A 1 1 * A 2 0 := by
    change (L * projekcjaGrenetaDet7Perm3 A) 0 0 = _
    rw [Matrix.mul_apply, Fin.sum_univ_succ]
    simp [L, projekcjaGrenetaDet7Perm3, Fin.sum_univ_succ]
    ring
  have hP0s : ∀ j : Fin 6, P 0 j.succ = 0 := by
    intro j
    change (L * projekcjaGrenetaDet7Perm3 A) 0 j.succ = 0
    rw [Matrix.mul_apply]
    fin_cases j <;> simp [L, projekcjaGrenetaDet7Perm3, Fin.sum_univ_succ]
  have hsub_ut : (P.submatrix Fin.succ Fin.succ).IsUpperTriangular := by
    intro i j hij
    dsimp only [Matrix.submatrix_apply]
    change (L * projekcjaGrenetaDet7Perm3 A) i.succ j.succ = 0
    rw [Matrix.mul_apply]
    fin_cases i <;> fin_cases j <;> simp_all [L, projekcjaGrenetaDet7Perm3, Fin.sum_univ_succ]
  have hsub_diag : ∀ i : Fin 6, (P.submatrix Fin.succ Fin.succ) i i = 1 := by
    intro i
    dsimp only [Matrix.submatrix_apply]
    change (L * projekcjaGrenetaDet7Perm3 A) i.succ i.succ = 1
    rw [Matrix.mul_apply]
    fin_cases i <;> simp [L, projekcjaGrenetaDet7Perm3, Fin.sum_univ_succ]
  have hsub_det : (P.submatrix Fin.succ Fin.succ).det = 1 := by
    rw [Matrix.det_of_isUpperTriangular hsub_ut]
    exact Finset.prod_eq_one (fun i _ => hsub_diag i)
  rw [hdet_mul]
  change P.det = A.permanent
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  simp [hP0s, hsub_det, hP00, perm_fin_three]

/-- **Zbiorcze twierdzenie pośrednie Korytarza `P vs NP` (`Goal_28`):**
łączy zgodność klina `2×2` i przeszkodę Pólyi (1913) `3×3` nad `ℝ` oraz `ℂ`, pełną eksplozję `2^k`
arkuszy na torze CRT oraz redukcję bisekcji `O(log N)` faktoryzacji (faza `a = 1`) na progu Mandersa–Adlemana. -/
theorem p_vs_np_most_posredni_klin_crt_zestaw :
    ((∀ A : Matrix (Fin 2) (Fin 2) ℝ,
        A.permanent =
          (Matrix.of fun i j : Fin 2 => (if i = 0 ∧ j = 1 then (-1 : ℝ) else 1) * A i j).det) ∧
     (∀ S : Matrix (Fin 3) (Fin 3) ℝ,
        ¬ ∀ A : Matrix (Fin 3) (Fin 3) ℝ,
          A.permanent = (Matrix.of fun i j : Fin 3 => S i j * A i j).det)) ∧
    ((∀ A : Matrix (Fin 2) (Fin 2) ℂ,
        A.permanent =
          (Matrix.of fun i j : Fin 2 => (if i = 0 ∧ j = 1 then (-1 : ℂ) else 1) * A i j).det) ∧
     (∀ S : Matrix (Fin 3) (Fin 3) ℂ,
        ¬ ∀ A : Matrix (Fin 3) (Fin 3) ℂ,
          A.permanent = (Matrix.of fun i j : Fin 3 => S i j * A i j).det)) ∧
    (∀ (primes : List ℕ) (N : ℕ) [NeZero N],
      N = primes.prod → primes.Nodup → (∀ p ∈ primes, p.Prime ∧ p ≠ 2) →
      Fintype.card {x : ZMod N // x ^ 2 = 1} = 2 ^ primes.length ∧
      (2 ≤ primes.length →
        Fintype.card {x : ZMod N // x ^ 2 = 1 ∧ x ≠ 1 ∧ x ≠ -1} = 2 ^ primes.length - 2 ∧
        (∃ x : ZMod N, x ^ 2 = 1 ∧ x ≠ 1 ∧ x ≠ -1) ∧
        ∀ x : ZMod N, x ^ 2 = 1 → x ≠ 1 → x ≠ -1 →
          2 ≤ x.val ∧ x.val ≤ N - 2 ∧ x.val ^ 2 % N = 1 ∧
          1 < Nat.gcd (x.val - 1) N ∧ Nat.gcd (x.val - 1) N < N ∧ Nat.gcd (x.val - 1) N ∣ N)) ∧
    (∀ (primes : List ℕ) (N : ℕ) [NeZero N],
      N = primes.prod → primes.Nodup → (∀ p ∈ primes, p.Prime ∧ p ≠ 2) → 2 ≤ primes.length →
      ∀ (steps : ℕ), N - 4 < 2 ^ steps →
      ∀ (oracle : ℕ → Bool),
        (∀ B : ℕ, oracle B = true ↔ ∃ x : ℕ, x ≤ B ∧ 2 ≤ x ∧ x ≤ N - 2 ∧ x ^ 2 % N = 1) →
        let x₀ := bisekcjaProguCRT oracle 2 (N - 2) steps
        let d := Nat.gcd (x₀ - 1) N
        2 ≤ x₀ ∧ x₀ ≤ N - 2 ∧ x₀ ^ 2 % N = 1 ∧
        (∀ y < x₀, ¬ (2 ≤ y ∧ y ≤ N - 2 ∧ y ^ 2 % N = 1)) ∧
        1 < d ∧ d < N ∧ d ∣ N) :=
  ⟨polya_klin_2x2_vs_przeszkoda_3x3 (R := ℝ) (by norm_num),
   polya_klin_2x2_vs_przeszkoda_3x3 (R := ℂ) (by norm_num),
   fun primes N _ hN hnd hodd =>
     crt_hiperszescian_2_do_k_i_siodla_faktoryzacji primes N hN hnd hodd,
   fun primes N _ hN hnd hodd hlen steps hsteps oracle horacle =>
     most_progu_mandersa_adlemana_faktoryzuje_crt
       primes N hN hnd hodd hlen steps hsteps oracle horacle⟩

end LekcjaModulo.KorytarzPvsNP
