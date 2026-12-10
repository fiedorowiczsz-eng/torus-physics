/-
Copyright (c) 2026 Szymon Fiedorowicz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Szymon Fiedorowicz
-/
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Tactic
import TorusPhysics.Spec

/-!
# Branch II — Post-Audit Closure: Local Radical Ideals `Dℤ` vs Global Pasten–Leibniz Determinants

Wave 2.1 modular proof unit (`0 sorryAx`, standard axioms only, Safeguard A compliant):
Formalizes the exact ideal classification of determinants `canonicalWedge (a, d_a) (b, d_b)`
attainable on a coprime `abc` triple `a + b = c`:
1. `lokalny_klin_osiagalny_ideal_iff`: Local divisibility lifts `ga ∣ da, gb ∣ db, gc ∣ dc`
   with `da + db = dc` (`Goal_22`) generate **precisely** the principal ideal `(abc / rad(abc)) ℤ` (`Dℤ`).
2. `pochodnaPastena_leibniz` & `kazda_pochodna_leibniza_eq_pasten`: Every global Leibniz map
   `d : ℕ → ℤ` coincides on `n ≠ 0` with Pasten's weighted prime derivative
   `pochodnaPastena t n = ∑_{p ∣ n} (n / p) v_p(n) t_p`.
3. `globalny_klin_leibniza_ideal_iff`: Via three-minor kernel characterization `obraz_jadra_przez_minory`,
   global integer Leibniz derivatives generate **precisely**
   `(gcd(c A B, b A C, a B C) / gcd(A, B, C)) ℤ` where `A = H(a), B = H(b), C = H(c)`.
4. `lokalny_vs_globalny_klin_separacja_3_13_16`: On `3 + 13 = 16`, local witnesses achieve `W = 8`
   while every global Leibniz derivation forces `16 ∣ W` (attained at `W = 16` via `t = (-1, 1)` on `(3, 13)`).
-/

set_option autoImplicit false

namespace LekcjaModulo.LabAbcGRH

open scoped BigOperators
open Finset

/-! ## 1. Lokalny ideał `Dℤ` w `Goal_22` -/

/-- W dowolnej trójce względnie pierwszej `a + b = c` przy `gₓ · rad(x) = x`, zbiór wszystkich
wyznaczników osiągalnych z lokalnych warunków podzielności `gₓ ∣ dₓ` oraz addytywności
`da + db = dc` stanowi dokładnie główny ideał `(gₐ · g_b · g_c) ℤ` (`D = abc / rad(abc)`). -/
theorem lokalny_klin_osiagalny_ideal_iff {a b c ga gb gc : ℕ}
    (habc : a + b = c) (hcop : Nat.Coprime a b)
    (ha_sp : a = ga * TorusPhysics.Spec.rad a)
    (hb_sp : b = gb * TorusPhysics.Spec.rad b)
    (hc_sp : c = gc * TorusPhysics.Spec.rad c)
    (w : ℤ) :
    (∃ da db dc : ℤ, da + db = dc ∧ (ga : ℤ) ∣ da ∧ (gb : ℤ) ∣ db ∧
      (gc : ℤ) ∣ dc ∧ TorusPhysics.Spec.canonicalWedge ((a : ℤ), da) ((b : ℤ), db) = w) ↔
    ((ga * gb * gc : ℕ) : ℤ) ∣ w := by
  constructor
  · rintro ⟨da, db, dc, hadd, hda, hdb, hdc, rfl⟩
    have hac : Nat.Coprime a c := by
      rw [← habc]; exact Nat.coprime_self_add_right.mpr hcop
    have hbc : Nat.Coprime b c := by
      rw [← habc, Nat.add_comm]; exact Nat.coprime_self_add_right.mpr hcop.symm
    let W : ℤ := TorusPhysics.Spec.canonicalWedge ((a : ℤ), da) ((b : ℤ), db)
    have hga_dvd_a : ga ∣ a := ⟨TorusPhysics.Spec.rad a, ha_sp⟩
    have hgb_dvd_b : gb ∣ b := ⟨TorusPhysics.Spec.rad b, hb_sp⟩
    have hgc_dvd_c : gc ∣ c := ⟨TorusPhysics.Spec.rad c, hc_sp⟩
    have hga_dvd_W : (ga : ℤ) ∣ W := by
      have hga_aZ : (ga : ℤ) ∣ (a : ℤ) := Int.natCast_dvd_natCast.mpr hga_dvd_a
      dsimp [W]; unfold TorusPhysics.Spec.canonicalWedge
      exact dvd_sub (dvd_mul_of_dvd_left hga_aZ db) (dvd_mul_of_dvd_left hda (b : ℤ))
    have hgb_dvd_W : (gb : ℤ) ∣ W := by
      have hgb_bZ : (gb : ℤ) ∣ (b : ℤ) := Int.natCast_dvd_natCast.mpr hgb_dvd_b
      dsimp [W, TorusPhysics.Spec.canonicalWedge]
      exact dvd_sub (dvd_mul_of_dvd_right hdb (a : ℤ)) (dvd_mul_of_dvd_right hgb_bZ da)
    have hgc_dvd_W : (gc : ℤ) ∣ W := by
      have habc_Z : (a : ℤ) + (b : ℤ) = (c : ℤ) := by exact_mod_cast habc
      have hW_ac : W = (a : ℤ) * dc - da * (c : ℤ) := by
        dsimp [W]; unfold TorusPhysics.Spec.canonicalWedge
        rw [← hadd, ← habc_Z]; ring
      have hgc_cZ : (gc : ℤ) ∣ (c : ℤ) := Int.natCast_dvd_natCast.mpr hgc_dvd_c
      rw [hW_ac]
      exact dvd_sub (dvd_mul_of_dvd_right hdc (a : ℤ)) (dvd_mul_of_dvd_right hgc_cZ da)
    have hdvd_ga : ga ∣ W.natAbs := Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hga_dvd_W)
    have hdvd_gb : gb ∣ W.natAbs := Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hgb_dvd_W)
    have hdvd_gc : gc ∣ W.natAbs := Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hgc_dvd_W)
    have hga_gb : Nat.Coprime ga gb := (hcop.coprime_dvd_left hga_dvd_a).coprime_dvd_right hgb_dvd_b
    have hga_gc : Nat.Coprime ga gc := (hac.coprime_dvd_left hga_dvd_a).coprime_dvd_right hgc_dvd_c
    have hgb_gc : Nat.Coprime gb gc := (hbc.coprime_dvd_left hgb_dvd_b).coprime_dvd_right hgc_dvd_c
    have hdvd_all : ga * gb * gc ∣ W.natAbs :=
      (hga_gc.mul_left hgb_gc).mul_dvd_of_dvd_of_dvd
        (hga_gb.mul_dvd_of_dvd_of_dvd hdvd_ga hdvd_gb) hdvd_gc
    exact Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hdvd_all)
  · rintro ⟨k, rfl⟩
    have hra : TorusPhysics.Spec.rad a ∣ a := Nat.prod_primeFactors_dvd a
    have hrb : TorusPhysics.Spec.rad b ∣ b := Nat.prod_primeFactors_dvd b
    have hcop_rarb := (hcop.coprime_dvd_left hra).coprime_dvd_right hrb
    have hbez := Nat.gcd_eq_gcd_ab (TorusPhysics.Spec.rad a) (TorusPhysics.Spec.rad b)
    change ((Nat.gcd (TorusPhysics.Spec.rad a) (TorusPhysics.Spec.rad b) : ℕ) : ℤ) = _ at hbez
    rw [hcop_rarb] at hbez
    let u : ℤ := -Nat.gcdB (TorusPhysics.Spec.rad a) (TorusPhysics.Spec.rad b)
    let v : ℤ := Nat.gcdA (TorusPhysics.Spec.rad a) (TorusPhysics.Spec.rad b)
    let da : ℤ := (ga : ℤ) * ((gc : ℤ) * u)
    let db : ℤ := (gb : ℤ) * ((gc : ℤ) * v)
    let dc : ℤ := da + db
    have hW_val : TorusPhysics.Spec.canonicalWedge ((a : ℤ), da) ((b : ℤ), db) =
        ((ga * gb * gc : ℕ) : ℤ) := by
      unfold TorusPhysics.Spec.canonicalWedge
      have haZ : (a : ℤ) = (ga : ℤ) * (TorusPhysics.Spec.rad a : ℤ) := by exact_mod_cast ha_sp
      have hbZ : (b : ℤ) = (gb : ℤ) * (TorusPhysics.Spec.rad b : ℤ) := by exact_mod_cast hb_sp
      have h1 : (TorusPhysics.Spec.rad a : ℤ) * v - (TorusPhysics.Spec.rad b : ℤ) * u = 1 := by
        dsimp [u, v]; push_cast at hbez; linarith
      rw [haZ, hbZ]
      calc
        (ga : ℤ) * (TorusPhysics.Spec.rad a : ℤ) * db -
            da * ((gb : ℤ) * (TorusPhysics.Spec.rad b : ℤ))
          = (ga : ℤ) * (gb : ℤ) * (gc : ℤ) *
              ((TorusPhysics.Spec.rad a : ℤ) * v - (TorusPhysics.Spec.rad b : ℤ) * u) := by
                dsimp [da, db]; ring
        _ = (ga : ℤ) * (gb : ℤ) * (gc : ℤ) * 1 := by rw [h1]
        _ = ((ga * gb * gc : ℕ) : ℤ) := by push_cast; ring
    refine ⟨da * k, db * k, dc * k, by dsimp [dc]; ring,
      ⟨gc * u * k, by dsimp [da]; ring⟩, ⟨gc * v * k, by dsimp [db]; ring⟩,
      ⟨(ga * u + gb * v) * k, by dsimp [dc, da, db]; ring⟩, ?_⟩
    rw [← hW_val]
    unfold TorusPhysics.Spec.canonicalWedge
    ring

/-! ## 2. Ważona pochodna Pastena i pełna charakteryzacja reguły Leibniza -/

/-- Współczynnik wagi pierwszej `p` w ważonej pochodnej Pastena liczby `n`: `(n / p) · v_p(n)`. -/
def wspolczynnikPastena (n p : ℕ) : ℕ :=
  (n / p) * (n.factorization p)

/-- Ważona całkowitowartościowa pochodna arytmetyczna Pastena dla wag pierwszych `t : ℕ → ℤ`. -/
def pochodnaPastena (t : ℕ → ℤ) (n : ℕ) : ℤ :=
  ∑ p ∈ n.primeFactors, (wspolczynnikPastena n p : ℤ) * t p

/-- Dzielnik modułowy obrazu pochodnej Pastena na `n`: `H(n) = gcd_{p ∣ n} ((n / p) · v_p(n))`. -/
def modulPastena (n : ℕ) : ℕ :=
  n.primeFactors.fold Nat.gcd (0 : ℕ) (wspolczynnikPastena n)

/-- Każda pochodna Pastena spełnia globalną regułę iloczynu Leibniza na całym `ℕ`. -/
theorem pochodnaPastena_leibniz (t : ℕ → ℤ) (x y : ℕ) :
    pochodnaPastena t (x * y) = (x : ℤ) * pochodnaPastena t y + (y : ℤ) * pochodnaPastena t x := by
  by_cases hx : x = 0
  · subst hx; simp [pochodnaPastena]
  by_cases hy : y = 0
  · subst hy; simp [pochodnaPastena]
  have hpf : (x * y).primeFactors = x.primeFactors ∪ y.primeFactors := Nat.primeFactors_mul hx hy
  have hfac : ∀ p, (x * y).factorization p = x.factorization p + y.factorization p := by
    intro p; rw [Nat.factorization_mul hx hy, Finsupp.add_apply]
  have hterm : ∀ p ∈ x.primeFactors ∪ y.primeFactors,
      (wspolczynnikPastena (x * y) p : ℤ) * t p =
        (x : ℤ) * (if p ∈ y.primeFactors then (wspolczynnikPastena y p : ℤ) * t p else 0) +
        (y : ℤ) * (if p ∈ x.primeFactors then (wspolczynnikPastena x p : ℤ) * t p else 0) := by
    intro p _
    have hp_term1 : ((x * y / p * x.factorization p : ℕ) : ℤ) =
        (y : ℤ) * (if p ∈ x.primeFactors then (wspolczynnikPastena x p : ℤ) else 0) := by
      by_cases hpx : p ∈ x.primeFactors
      · have hd : p ∣ x := Nat.dvd_of_mem_primeFactors hpx
        simp only [hpx, ↓reduceIte]
        rw [← Nat.div_mul_right_comm hd y, wspolczynnikPastena]
        push_cast; ring
      · have hfz : x.factorization p = 0 := by
          rw [← Nat.support_factorization, Finsupp.mem_support_iff, not_not] at hpx; exact hpx
        simp only [hpx, ↓reduceIte, hfz]
        simp
    have hp_term2 : ((x * y / p * y.factorization p : ℕ) : ℤ) =
        (x : ℤ) * (if p ∈ y.primeFactors then (wspolczynnikPastena y p : ℤ) else 0) := by
      by_cases hpy : p ∈ y.primeFactors
      · have hd : p ∣ y := Nat.dvd_of_mem_primeFactors hpy
        simp only [hpy, ↓reduceIte]
        rw [Nat.mul_div_assoc x hd, wspolczynnikPastena]
        push_cast; ring
      · have hfz : y.factorization p = 0 := by
          rw [← Nat.support_factorization, Finsupp.mem_support_iff, not_not] at hpy; exact hpy
        simp only [hpy, ↓reduceIte, hfz]
        simp
    unfold wspolczynnikPastena
    rw [hfac p, Nat.mul_add]
    push_cast
    calc
      (((x * y / p : ℕ) : ℤ) * (x.factorization p : ℤ) +
          ((x * y / p : ℕ) : ℤ) * (y.factorization p : ℤ)) * t p
        = (((x * y / p * x.factorization p : ℕ) : ℤ)) * t p +
          (((x * y / p * y.factorization p : ℕ) : ℤ)) * t p := by push_cast; ring
      _ = (y : ℤ) * (if p ∈ x.primeFactors then (wspolczynnikPastena x p : ℤ) else 0) * t p +
          (x : ℤ) * (if p ∈ y.primeFactors then (wspolczynnikPastena y p : ℤ) else 0) * t p := by
            rw [hp_term1, hp_term2]
      _ = (x : ℤ) * (if p ∈ y.primeFactors then (wspolczynnikPastena y p : ℤ) * t p else 0) +
          (y : ℤ) * (if p ∈ x.primeFactors then (wspolczynnikPastena x p : ℤ) * t p else 0) := by
            split_ifs <;> ring
  unfold pochodnaPastena
  rw [hpf, Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.sum_filter, ← Finset.sum_filter]
  have hf_y : (x.primeFactors ∪ y.primeFactors).filter (fun p => p ∈ y.primeFactors) = y.primeFactors := by
    ext p; simp only [Finset.mem_filter, Finset.mem_union, and_iff_right_iff_imp]; intro h; right; exact h
  have hf_x : (x.primeFactors ∪ y.primeFactors).filter (fun p => p ∈ x.primeFactors) = x.primeFactors := by
    ext p; simp only [Finset.mem_filter, Finset.mem_union, and_iff_right_iff_imp]; intro h; left; exact h
  rw [hf_y, hf_x]

/-- Twierdzenie o uniwersalności: **każda** funkcja `d : ℕ → ℤ` spełniająca regułę Leibniza na `ℕ`
jest na liczbach dodatnich `n ≠ 0` identyczna z pochodną Pastena dla wag pierwszych `p ↦ d p`. -/
theorem kazda_pochodna_leibniza_eq_pasten (d : ℕ → ℤ)
    (hleib : ∀ x y : ℕ, d (x * y) = (x : ℤ) * d y + (y : ℤ) * d x) {n : ℕ} (hn : n ≠ 0) :
    d n = pochodnaPastena (fun p => d p) n := by
  revert hn
  refine Nat.recOnMul ?_ ?_ ?_ ?_ n
  · intro h; exact absurd rfl h
  · intro _
    have h1 := hleib 1 1
    simp only [mul_one, Nat.cast_one, one_mul] at h1
    simp [pochodnaPastena]; linarith
  · intro p hp _
    have hp1 : wspolczynnikPastena p p = 1 := by
      simp [wspolczynnikPastena, Nat.div_self hp.pos, Nat.Prime.factorization_self hp]
    rw [pochodnaPastena, Nat.Prime.primeFactors hp, Finset.sum_singleton, hp1]
    simp
  · intro x y ihx ihy hxy
    obtain ⟨hx, hy⟩ := mul_ne_zero_iff.mp hxy
    rw [hleib x y, pochodnaPastena_leibniz, ihx hx, ihy hy]

private lemma fold_gcd_dvd_sum (t : ℕ → ℤ) (S : Finset ℕ) (f : ℕ → ℕ) :
    ((S.fold Nat.gcd 0 f : ℕ) : ℤ) ∣ ∑ p ∈ S, (f p : ℤ) * t p := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.fold_insert ha, Finset.sum_insert ha]
    have h1 : ((Nat.gcd (f a) (s.fold Nat.gcd 0 f) : ℕ) : ℤ) ∣ (f a : ℤ) :=
      Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _)
    have h2 : ((Nat.gcd (f a) (s.fold Nat.gcd 0 f) : ℕ) : ℤ) ∣ ((s.fold Nat.gcd 0 f : ℕ) : ℤ) :=
      Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)
    exact dvd_add (dvd_mul_of_dvd_left h1 _) (dvd_trans h2 ih)

private lemma fold_gcd_bezout_exists (S : Finset ℕ) (f : ℕ → ℕ) :
    ∃ t : ℕ → ℤ, (∀ p ∉ S, t p = 0) ∧
      ∑ p ∈ S, (f p : ℤ) * t p = ((S.fold Nat.gcd 0 f : ℕ) : ℤ) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, fun _ _ => rfl, by simp⟩
  | @insert a s ha ih =>
    rcases ih with ⟨ts, hts_supp, hts_sum⟩
    have hbez := Nat.gcd_eq_gcd_ab (f a) (s.fold Nat.gcd (0 : ℕ) f)
    let u := Nat.gcdA (f a) (s.fold Nat.gcd (0 : ℕ) f)
    let v := Nat.gcdB (f a) (s.fold Nat.gcd (0 : ℕ) f)
    refine ⟨fun p => if p = a then u else v * ts p, ?_, ?_⟩
    · intro p hp
      have hpa : p ≠ a := fun h => hp (h ▸ Finset.mem_insert_self a s)
      have hps : p ∉ s := fun h => hp (Finset.mem_insert_of_mem h)
      simp [hpa, hts_supp p hps]
    · rw [Finset.fold_insert ha, Finset.sum_insert ha]
      simp only [↓reduceIte]
      have hsum_s : ∑ p ∈ s, (f p : ℤ) * (if p = a then u else v * ts p) =
          v * ∑ p ∈ s, (f p : ℤ) * ts p := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p hp => ?_
        have hpa : p ≠ a := fun h => ha (h ▸ hp)
        simp only [hpa, ↓reduceIte]
        ring
      rw [hsum_s, hts_sum]
      linarith [hbez]

private lemma fold_gcd_eq_zero_iff (S : Finset ℕ) (f : ℕ → ℕ) :
    S.fold Nat.gcd (0 : ℕ) f = 0 ↔ ∀ p ∈ S, f p = 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.fold_insert ha, Nat.gcd_eq_zero_iff, ih]
    simp

private lemma modulPastena_pos {n : ℕ} (hn : 2 ≤ n) : 0 < modulPastena n := by
  by_contra h0
  have hzero : modulPastena n = 0 := by omega
  unfold modulPastena at hzero
  rw [fold_gcd_eq_zero_iff] at hzero
  obtain ⟨p, hp_prime, hp_dvd⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
  have hp_mem : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp_prime, hp_dvd, by omega⟩
  have hwf := hzero p hp_mem
  unfold wspolczynnikPastena at hwf
  have h1 : 0 < n / p := Nat.div_pos (Nat.le_of_dvd (by omega) hp_dvd) hp_prime.pos
  have h2 : 0 < n.factorization p := Nat.Prime.factorization_pos_of_dvd hp_prime (by omega) hp_dvd
  have hmul : 0 < (n / p) * (n.factorization p) := Nat.mul_pos h1 h2
  omega

/-! ## 3. Trzy minory i globalny ideał pochodnych Leibniza–Pastena -/

/-- Lemat algebraiczny o obrazie jądra wiersza prymitywnego `(r₁, r₂, r₃)` (ze świadkiem Bézouta
`(t₁, t₂, t₃)`) przez drugi wiersz `(s₁, s₂, s₃)`: zbiór osiągalnych wartości równa się dokładnie
ideałowi generowanemu przez trzy minory `2 × 2` (`rᵢ sⱼ − rⱼ sᵢ`). -/
theorem obraz_jadra_przez_minory
    (r₁ r₂ r₃ s₁ s₂ s₃ t₁ t₂ t₃ w : ℤ)
    (hbez : r₁ * t₁ + r₂ * t₂ + r₃ * t₃ = 1) :
    (∃ x y z : ℤ, r₁ * x + r₂ * y + r₃ * z = 0 ∧ s₁ * x + s₂ * y + s₃ * z = w) ↔
    (∃ k l m : ℤ,
      k * (r₁ * s₂ - r₂ * s₁) + l * (r₁ * s₃ - r₃ * s₁) + m * (r₂ * s₃ - r₃ * s₂) = w) := by
  constructor
  · rintro ⟨x, y, z, hker, rfl⟩
    refine ⟨t₁ * y - t₂ * x, t₁ * z - t₃ * x, t₂ * z - t₃ * y, ?_⟩
    linear_combination (s₁ * x + s₂ * y + s₃ * z) * hbez - (s₁ * t₁ + s₂ * t₂ + s₃ * t₃) * hker
  · rintro ⟨k, l, m, rfl⟩
    refine ⟨-r₂ * k - r₃ * l, r₁ * k - r₃ * m, r₁ * l + r₂ * m, ?_, ?_⟩ <;> ring

/-- Dokładny generator ideału globalnych wyznaczników Pastena dla względnie pierwszej trójki `a + b = c`:
`G(a, b, c) = gcd(c A B, b A C, a B C) / gcd(A, B, C)`, gdzie `A = H(a), B = H(b), C = H(c)`. -/
def generatorGlobalnegoKlinaPastena (a b c : ℕ) : ℕ :=
  let A := modulPastena a
  let B := modulPastena b
  let C := modulPastena c
  Nat.gcd (Nat.gcd (c * A * B) (b * A * C)) (a * B * C) / Nat.gcd (Nat.gcd A B) C

private lemma pasten_eval_disjoint_sum (n : ℕ) (ta tb tc : ℕ → ℤ)
    (t : ℕ → ℤ) (ht : ∀ p ∈ n.primeFactors, t p = (fun q => ta q * 1 + tb q * 0 + tc q * 0) p) :
    pochodnaPastena t n = ∑ p ∈ n.primeFactors, (wspolczynnikPastena n p : ℤ) * ta p := by
  unfold pochodnaPastena
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [ht p hp]; ring

/-- **Twierdzenie o globalnym ideale wyznaczników Pastena (`↔`):**
dla dowolnej dodatniej względnie pierwszej trójki `a + b = c` zbiór wyznaczników
`canonicalWedge (a, d a) (b, d b)` osiągalnych przez **globalną** pochodną całkowitą `d : ℕ → ℤ`
spełniającą wszędzie regułę Leibniza i addytywność `d a + d b = d c` wynosi dokładnie
`(generatorGlobalnegoKlinaPastena a b c) ℤ`. -/
theorem globalny_klin_leibniza_ideal_iff {a b c : ℕ}
    (ha : 0 < a) (hb : 0 < b) (habc : a + b = c) (hcop : Nat.Coprime a b) (w : ℤ) :
    (∃ d : ℕ → ℤ, (∀ x y : ℕ, d (x * y) = (x : ℤ) * d y + (y : ℤ) * d x) ∧
      d a + d b = d c ∧ TorusPhysics.Spec.canonicalWedge ((a : ℤ), d a) ((b : ℤ), d b) = w) ↔
    (generatorGlobalnegoKlinaPastena a b c : ℤ) ∣ w := by
  let A := modulPastena a
  let B := modulPastena b
  let C := modulPastena c
  let g := Nat.gcd (Nat.gcd A B) C
  have hc2 : 2 ≤ c := by omega
  have hC_pos : 0 < C := modulPastena_pos hc2
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right (Nat.gcd A B) hC_pos
  have hgA : g ∣ A := dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
  have hgB : g ∣ B := dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
  have hgC : g ∣ C := Nat.gcd_dvd_right _ _
  let r₁ : ℤ := (A / g : ℕ)
  let r₂ : ℤ := (B / g : ℕ)
  let r₃ : ℤ := -((C / g : ℕ) : ℤ)
  have hr₁_mul : (g : ℤ) * r₁ = (A : ℤ) := by
    dsimp [r₁]; exact_mod_cast Nat.mul_div_cancel' hgA
  have hr₂_mul : (g : ℤ) * r₂ = (B : ℤ) := by
    dsimp [r₂]; exact_mod_cast Nat.mul_div_cancel' hgB
  have hr₃_mul : (g : ℤ) * (-r₃) = (C : ℤ) := by
    dsimp [r₃]; rw [neg_neg]; exact_mod_cast Nat.mul_div_cancel' hgC
  have hbez_r : ∃ t₁ t₂ t₃ : ℤ, r₁ * t₁ + r₂ * t₂ + r₃ * t₃ = 1 := by
    have h1 := Nat.gcd_eq_gcd_ab (Nat.gcd A B) C
    have h2 := Nat.gcd_eq_gcd_ab A B
    let u₁ := Nat.gcdA A B
    let v₁ := Nat.gcdB A B
    let u₂ := Nat.gcdA (Nat.gcd A B) C
    let v₂ := Nat.gcdB (Nat.gcd A B) C
    refine ⟨u₁ * u₂, v₁ * u₂, -v₂, ?_⟩
    have hg_ne : (g : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hg_pos.ne'
    apply mul_left_cancel₀ hg_ne
    calc
      (g : ℤ) * (r₁ * (u₁ * u₂) + r₂ * (v₁ * u₂) + r₃ * (-v₂))
        = ((g : ℤ) * r₁) * (u₁ * u₂) + ((g : ℤ) * r₂) * (v₁ * u₂) + ((g : ℤ) * (-r₃)) * v₂ := by ring
      _ = ((A : ℤ) * u₁ + (B : ℤ) * v₁) * u₂ + (C : ℤ) * v₂ := by rw [hr₁_mul, hr₂_mul, hr₃_mul]; ring
      _ = (Nat.gcd A B : ℤ) * u₂ + (C : ℤ) * v₂ := by rw [← h2]
      _ = (g : ℤ) * 1 := by rw [← h1]; ring
  rcases hbez_r with ⟨t₁, t₂, t₃, hbez⟩
  let s₁ : ℤ := -(b : ℤ) * (A : ℤ)
  let s₂ : ℤ := (a : ℤ) * (B : ℤ)
  let s₃ : ℤ := 0
  let m₁ : ℕ := c * A * B / g
  let m₂ : ℕ := b * A * C / g
  let m₃ : ℕ := a * B * C / g
  have hm₁_mul : c * A * B = g * m₁ := by
    have hd : g ∣ c * A * B := dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hgA c) B
    exact (Nat.mul_div_cancel' hd).symm
  have hm₂_mul : b * A * C = g * m₂ := by
    have hd : g ∣ b * A * C := dvd_mul_of_dvd_right hgC _
    exact (Nat.mul_div_cancel' hd).symm
  have hm₃_mul : a * B * C = g * m₃ := by
    have hd : g ∣ a * B * C := dvd_mul_of_dvd_right hgC _
    exact (Nat.mul_div_cancel' hd).symm
  have hgen_eq : generatorGlobalnegoKlinaPastena a b c = Nat.gcd (Nat.gcd m₁ m₂) m₃ := by
    change Nat.gcd (Nat.gcd (c * A * B) (b * A * C)) (a * B * C) / g = _
    rw [hm₁_mul, hm₂_mul, hm₃_mul, Nat.gcd_mul_left, Nat.gcd_mul_left, Nat.mul_div_cancel_left _ hg_pos]
  have hmin1 : r₁ * s₂ - r₂ * s₁ = (m₁ : ℤ) := by
    have hg_ne : (g : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hg_pos.ne'
    apply mul_left_cancel₀ hg_ne
    have habZ : (a : ℤ) + (b : ℤ) = (c : ℤ) := by exact_mod_cast habc
    have hm1Z : (g : ℤ) * (m₁ : ℤ) = (c : ℤ) * (A : ℤ) * (B : ℤ) := by exact_mod_cast hm₁_mul.symm
    calc
      (g : ℤ) * (r₁ * s₂ - r₂ * s₁)
        = ((g : ℤ) * r₁) * s₂ - ((g : ℤ) * r₂) * s₁ := by ring
      _ = (A : ℤ) * ((a : ℤ) * (B : ℤ)) - (B : ℤ) * (-(b : ℤ) * (A : ℤ)) := by
            rw [hr₁_mul, hr₂_mul]
      _ = ((a : ℤ) + (b : ℤ)) * (A : ℤ) * (B : ℤ) := by ring
      _ = (g : ℤ) * (m₁ : ℤ) := by rw [habZ, hm1Z]
  have hmin2 : r₁ * s₃ - r₃ * s₁ = -(m₂ : ℤ) := by
    have hg_ne : (g : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hg_pos.ne'
    apply mul_left_cancel₀ hg_ne
    have hm2Z : (g : ℤ) * (m₂ : ℤ) = (b : ℤ) * (A : ℤ) * (C : ℤ) := by exact_mod_cast hm₂_mul.symm
    calc
      (g : ℤ) * (r₁ * s₃ - r₃ * s₁)
        = ((g : ℤ) * (-r₃)) * s₁ := by dsimp [s₃]; ring
      _ = (C : ℤ) * (-(b : ℤ) * (A : ℤ)) := by rw [hr₃_mul]
      _ = -((g : ℤ) * (m₂ : ℤ)) := by rw [hm2Z]; ring
      _ = (g : ℤ) * -(m₂ : ℤ) := by ring
  have hmin3 : r₂ * s₃ - r₃ * s₂ = (m₃ : ℤ) := by
    have hg_ne : (g : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hg_pos.ne'
    apply mul_left_cancel₀ hg_ne
    have hm3Z : (g : ℤ) * (m₃ : ℤ) = (a : ℤ) * (B : ℤ) * (C : ℤ) := by exact_mod_cast hm₃_mul.symm
    calc
      (g : ℤ) * (r₂ * s₃ - r₃ * s₂)
        = ((g : ℤ) * (-r₃)) * s₂ := by dsimp [s₃]; ring
      _ = (C : ℤ) * ((a : ℤ) * (B : ℤ)) := by rw [hr₃_mul]
      _ = (g : ℤ) * (m₃ : ℤ) := by rw [hm3Z]; ring
  constructor
  · rintro ⟨d, hleib, hadd, hW⟩
    have hda : d a = pochodnaPastena (fun p => d p) a :=
      kazda_pochodna_leibniza_eq_pasten d hleib ha.ne'
    have hdb : d b = pochodnaPastena (fun p => d p) b :=
      kazda_pochodna_leibniza_eq_pasten d hleib hb.ne'
    have hdc : d c = pochodnaPastena (fun p => d p) c :=
      kazda_pochodna_leibniza_eq_pasten d hleib (by omega)
    rcases fold_gcd_dvd_sum (fun p => d p) a.primeFactors (wspolczynnikPastena a) with ⟨x, hx⟩
    rcases fold_gcd_dvd_sum (fun p => d p) b.primeFactors (wspolczynnikPastena b) with ⟨y, hy⟩
    rcases fold_gcd_dvd_sum (fun p => d p) c.primeFactors (wspolczynnikPastena c) with ⟨z, hz⟩
    change pochodnaPastena (fun p => d p) a = (A : ℤ) * x at hx
    change pochodnaPastena (fun p => d p) b = (B : ℤ) * y at hy
    change pochodnaPastena (fun p => d p) c = (C : ℤ) * z at hz
    rw [← hda] at hx
    rw [← hdb] at hy
    rw [← hdc] at hz
    have hker : r₁ * x + r₂ * y + r₃ * z = 0 := by
      have hg_ne : (g : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hg_pos.ne'
      apply mul_left_cancel₀ hg_ne
      calc
        (g : ℤ) * (r₁ * x + r₂ * y + r₃ * z)
          = ((g : ℤ) * r₁) * x + ((g : ℤ) * r₂) * y - ((g : ℤ) * (-r₃)) * z := by ring
        _ = (A : ℤ) * x + (B : ℤ) * y - (C : ℤ) * z := by rw [hr₁_mul, hr₂_mul, hr₃_mul]
        _ = 0 := by linarith [hx, hy, hz, hadd]
    have hs_eq : s₁ * x + s₂ * y + s₃ * z = w := by
      rw [← hW]
      unfold TorusPhysics.Spec.canonicalWedge
      dsimp [s₁, s₂, s₃]
      rw [hx, hy]; ring
    obtain ⟨k, l, m, hklm⟩ :=
      (obraz_jadra_przez_minory r₁ r₂ r₃ s₁ s₂ s₃ t₁ t₂ t₃ w hbez).mp ⟨x, y, z, hker, hs_eq⟩
    rw [hmin1, hmin2, hmin3] at hklm
    rw [hgen_eq]
    have hd1 : (Nat.gcd (Nat.gcd m₁ m₂) m₃ : ℤ) ∣ (m₁ : ℤ) :=
      Int.natCast_dvd_natCast.mpr (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _))
    have hd2 : (Nat.gcd (Nat.gcd m₁ m₂) m₃ : ℤ) ∣ (m₂ : ℤ) :=
      Int.natCast_dvd_natCast.mpr (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _))
    have hd3 : (Nat.gcd (Nat.gcd m₁ m₂) m₃ : ℤ) ∣ (m₃ : ℤ) :=
      Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)
    rw [← hklm]
    exact dvd_add (dvd_add (dvd_mul_of_dvd_right hd1 k) (dvd_mul_of_dvd_right (dvd_neg.mpr hd2) l))
      (dvd_mul_of_dvd_right hd3 m)
  · rintro ⟨q, rfl⟩
    have h12 := Nat.gcd_eq_gcd_ab m₁ m₂
    have h123 := Nat.gcd_eq_gcd_ab (Nat.gcd m₁ m₂) m₃
    let u₁₂ := Nat.gcdA m₁ m₂
    let v₁₂ := Nat.gcdB m₁ m₂
    let u₀ := Nat.gcdA (Nat.gcd m₁ m₂) m₃
    let v₀ := Nat.gcdB (Nat.gcd m₁ m₂) m₃
    have hex_minor : ∃ k l m : ℤ,
        k * (r₁ * s₂ - r₂ * s₁) + l * (r₁ * s₃ - r₃ * s₁) + m * (r₂ * s₃ - r₃ * s₂) =
          (generatorGlobalnegoKlinaPastena a b c : ℤ) * q := by
      refine ⟨u₁₂ * u₀ * q, -(v₁₂ * u₀ * q), v₀ * q, ?_⟩
      rw [hmin1, hmin2, hmin3, hgen_eq]
      calc
        u₁₂ * u₀ * q * (m₁ : ℤ) + -(v₁₂ * u₀ * q) * -(m₂ : ℤ) + v₀ * q * (m₃ : ℤ)
          = (((m₁ : ℤ) * u₁₂ + (m₂ : ℤ) * v₁₂) * u₀ + (m₃ : ℤ) * v₀) * q := by ring
        _ = (Nat.gcd (Nat.gcd m₁ m₂) m₃ : ℤ) * q := by rw [← h12, ← h123]
    obtain ⟨x, y, z, hker, hs_eq⟩ :=
      (obraz_jadra_przez_minory r₁ r₂ r₃ s₁ s₂ s₃ t₁ t₂ t₃ _ hbez).mpr hex_minor
    obtain ⟨ta, hta_supp, hta_sum⟩ := fold_gcd_bezout_exists a.primeFactors (wspolczynnikPastena a)
    obtain ⟨tb, htb_supp, htb_sum⟩ := fold_gcd_bezout_exists b.primeFactors (wspolczynnikPastena b)
    obtain ⟨tc, htc_supp, htc_sum⟩ := fold_gcd_bezout_exists c.primeFactors (wspolczynnikPastena c)
    have hac : Nat.Coprime a c := by rw [← habc]; exact Nat.coprime_self_add_right.mpr hcop
    have hbc : Nat.Coprime b c := by rw [← habc, Nat.add_comm]; exact Nat.coprime_self_add_right.mpr hcop.symm
    have hd_ab : Disjoint a.primeFactors b.primeFactors := hcop.disjoint_primeFactors
    have hd_ac : Disjoint a.primeFactors c.primeFactors := hac.disjoint_primeFactors
    have hd_bc : Disjoint b.primeFactors c.primeFactors := hbc.disjoint_primeFactors
    let t : ℕ → ℤ := fun p => x * ta p + y * tb p + z * tc p
    have hda : pochodnaPastena t a = (A : ℤ) * x := by
      unfold pochodnaPastena
      calc
        ∑ p ∈ a.primeFactors, (wspolczynnikPastena a p : ℤ) * (x * ta p + y * tb p + z * tc p)
          = x * ∑ p ∈ a.primeFactors, (wspolczynnikPastena a p : ℤ) * ta p := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun p hp => ?_
            have hpb : p ∉ b.primeFactors := Finset.disjoint_left.mp hd_ab hp
            have hpc : p ∉ c.primeFactors := Finset.disjoint_left.mp hd_ac hp
            rw [htb_supp p hpb, htc_supp p hpc]; ring
        _ = (A : ℤ) * x := by rw [hta_sum]; change x * (A : ℤ) = (A : ℤ) * x; ring
    have hdb : pochodnaPastena t b = (B : ℤ) * y := by
      unfold pochodnaPastena
      calc
        ∑ p ∈ b.primeFactors, (wspolczynnikPastena b p : ℤ) * (x * ta p + y * tb p + z * tc p)
          = y * ∑ p ∈ b.primeFactors, (wspolczynnikPastena b p : ℤ) * tb p := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun p hp => ?_
            have hpa : p ∉ a.primeFactors := Finset.disjoint_right.mp hd_ab hp
            have hpc : p ∉ c.primeFactors := Finset.disjoint_left.mp hd_bc hp
            rw [hta_supp p hpa, htc_supp p hpc]; ring
        _ = (B : ℤ) * y := by rw [htb_sum]; change y * (B : ℤ) = (B : ℤ) * y; ring
    have hdc : pochodnaPastena t c = (C : ℤ) * z := by
      unfold pochodnaPastena
      calc
        ∑ p ∈ c.primeFactors, (wspolczynnikPastena c p : ℤ) * (x * ta p + y * tb p + z * tc p)
          = z * ∑ p ∈ c.primeFactors, (wspolczynnikPastena c p : ℤ) * tc p := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun p hp => ?_
            have hpa : p ∉ a.primeFactors := Finset.disjoint_right.mp hd_ac hp
            have hpb : p ∉ b.primeFactors := Finset.disjoint_right.mp hd_bc hp
            rw [hta_supp p hpa, htb_supp p hpb]; ring
        _ = (C : ℤ) * z := by rw [htc_sum]; change z * (C : ℤ) = (C : ℤ) * z; ring
    refine ⟨pochodnaPastena t, fun u v => pochodnaPastena_leibniz t u v, ?_, ?_⟩
    · rw [hda, hdb, hdc]
      calc
        (A : ℤ) * x + (B : ℤ) * y
          = ((g : ℤ) * r₁) * x + ((g : ℤ) * r₂) * y := by rw [hr₁_mul, hr₂_mul]
        _ = (g : ℤ) * (r₁ * x + r₂ * y + r₃ * z) + ((g : ℤ) * (-r₃)) * z := by ring
        _ = (C : ℤ) * z := by rw [hker, mul_zero, zero_add, hr₃_mul]
    · rw [← hs_eq, hda, hdb]
      unfold TorusPhysics.Spec.canonicalWedge
      dsimp [s₁, s₂, s₃]
      ring

/-! ## 4. Separacja `3 + 13 = 16` (`W_lok = 8` vs `W_glob = 16`) -/

/-- **Rozstrzygający świadek separacji `3 + 13 = 16`:**
1. Lokalne podniesienia z `Goal_22` generują dokładnie `8 ℤ` (świadczy trójka `(1, 7, 8)`).
2. **Każda** globalna pochodna całkowita `d : ℕ → ℤ` z regułą Leibniza i addytywnością `d 3 + d 13 = d 16`
   wymusza `16 ∣ W`, a wagi Pastena `(t₂=0, t₃=−1, t₁₃=1)` osiągają dokładnie `W = 16`. -/
theorem lokalny_vs_globalny_klin_separacja_3_13_16 :
    (TorusPhysics.Spec.rad 3 = 3 ∧ TorusPhysics.Spec.rad 13 = 13 ∧ TorusPhysics.Spec.rad 16 = 2 ∧
      ∃ da db dc : ℤ, da + db = dc ∧ (1 : ℤ) ∣ da ∧ (1 : ℤ) ∣ db ∧ (8 : ℤ) ∣ dc ∧
        TorusPhysics.Spec.canonicalWedge (3, da) (13, db) = 8) ∧
    (∀ d : ℕ → ℤ, (∀ x y : ℕ, d (x * y) = (x : ℤ) * d y + (y : ℤ) * d x) → d 3 + d 13 = d 16 →
      (16 : ℤ) ∣ TorusPhysics.Spec.canonicalWedge ((3 : ℤ), d 3) (13, d 13)) ∧
    (∃ d : ℕ → ℤ, (∀ x y : ℕ, d (x * y) = (x : ℤ) * d y + (y : ℤ) * d x) ∧ d 3 + d 13 = d 16 ∧
      TorusPhysics.Spec.canonicalWedge ((3 : ℤ), d 3) (13, d 13) = 16) := by
  have hp3 : TorusPhysics.Spec.rad 3 = 3 := by
    unfold TorusPhysics.Spec.rad; rw [Nat.Prime.primeFactors (by decide)]; simp
  have hp13 : TorusPhysics.Spec.rad 13 = 13 := by
    unfold TorusPhysics.Spec.rad; rw [Nat.Prime.primeFactors (by decide)]; simp
  have hp16 : TorusPhysics.Spec.rad 16 = 2 := by
    rw [show (16 : ℕ) = 2 ^ 4 by norm_num]
    unfold TorusPhysics.Spec.rad
    rw [Nat.primeFactors_prime_pow (by decide) (by decide)]
    simp
  refine ⟨⟨hp3, hp13, hp16, 1, 7, 8, by norm_num [TorusPhysics.Spec.canonicalWedge]⟩, ?_, ?_⟩
  · intro d hleib hadd
    have h4 := hleib 2 2
    have h16 := hleib 4 4
    norm_num at h4 h16
    refine ⟨6 * d 2 - d 3, ?_⟩
    unfold TorusPhysics.Spec.canonicalWedge
    change 3 * d 13 - d 3 * 13 = 16 * (6 * d 2 - d 3)
    linarith
  · let t : ℕ → ℤ := fun p => if p = 13 then 1 else if p = 3 then -1 else 0
    let d : ℕ → ℤ := pochodnaPastena t
    have hd3 : d 3 = -1 := by
      dsimp [d, pochodnaPastena]
      rw [Nat.Prime.primeFactors (by decide)]
      simp [wspolczynnikPastena, t, Nat.Prime.factorization_self (by decide : Nat.Prime 3)]
    have hd13 : d 13 = 1 := by
      dsimp [d, pochodnaPastena]
      rw [Nat.Prime.primeFactors (by decide)]
      simp [wspolczynnikPastena, t, Nat.Prime.factorization_self (by decide : Nat.Prime 13)]
    have hd16 : d 16 = 0 := by
      dsimp [d, pochodnaPastena]
      rw [show (16 : ℕ) = 2 ^ 4 by norm_num, Nat.primeFactors_prime_pow (by decide) (by decide)]
      simp [wspolczynnikPastena, t]
    refine ⟨d, fun x y => pochodnaPastena_leibniz t x y, ?_, ?_⟩
    · rw [hd3, hd13, hd16]; norm_num
    · rw [hd3, hd13]; norm_num [TorusPhysics.Spec.canonicalWedge]

/-- **Główne twierdzenie po audycie (Klasyfikacja Ideałów Klina `Dℤ` vs Pastena):**
łączy dokładną charakteryzację lokalnego ideału `ga · gb · gc · ℤ`, globalny ideał trzech
minorów pochodnej Leibniza–Pastena `G(a,b,c) ℤ` oraz rozstrzygającą separację `8` vs `16`
na trójce `3 + 13 = 16`. -/
theorem lokalny_vs_globalny_klin_pastena_pelna_klasyfikacja :
    (∀ (a b c ga gb gc : ℕ), a + b = c → Nat.Coprime a b →
      a = ga * TorusPhysics.Spec.rad a →
      b = gb * TorusPhysics.Spec.rad b →
      c = gc * TorusPhysics.Spec.rad c →
      ∀ w : ℤ,
        (∃ da db dc : ℤ, da + db = dc ∧ (ga : ℤ) ∣ da ∧ (gb : ℤ) ∣ db ∧
          (gc : ℤ) ∣ dc ∧ TorusPhysics.Spec.canonicalWedge ((a : ℤ), da) ((b : ℤ), db) = w) ↔
        ((ga * gb * gc : ℕ) : ℤ) ∣ w) ∧
    (∀ (a b c : ℕ), 0 < a → 0 < b → a + b = c → Nat.Coprime a b → ∀ w : ℤ,
      (∃ d : ℕ → ℤ, (∀ x y : ℕ, d (x * y) = (x : ℤ) * d y + (y : ℤ) * d x) ∧
        d a + d b = d c ∧ TorusPhysics.Spec.canonicalWedge ((a : ℤ), d a) ((b : ℤ), d b) = w) ↔
      (generatorGlobalnegoKlinaPastena a b c : ℤ) ∣ w) ∧
    ((TorusPhysics.Spec.rad 3 = 3 ∧ TorusPhysics.Spec.rad 13 = 13 ∧ TorusPhysics.Spec.rad 16 = 2 ∧
      ∃ da db dc : ℤ, da + db = dc ∧ (1 : ℤ) ∣ da ∧ (1 : ℤ) ∣ db ∧ (8 : ℤ) ∣ dc ∧
        TorusPhysics.Spec.canonicalWedge (3, da) (13, db) = 8) ∧
     (∀ d : ℕ → ℤ, (∀ x y : ℕ, d (x * y) = (x : ℤ) * d y + (y : ℤ) * d x) → d 3 + d 13 = d 16 →
       (16 : ℤ) ∣ TorusPhysics.Spec.canonicalWedge ((3 : ℤ), d 3) (13, d 13)) ∧
     (∃ d : ℕ → ℤ, (∀ x y : ℕ, d (x * y) = (x : ℤ) * d y + (y : ℤ) * d x) ∧ d 3 + d 13 = d 16 ∧
       TorusPhysics.Spec.canonicalWedge ((3 : ℤ), d 3) (13, d 13) = 16)) :=
  ⟨fun _ _ _ _ _ _ habc hcop ha hb hc w =>
     lokalny_klin_osiagalny_ideal_iff habc hcop ha hb hc w,
   fun _ _ _ ha hb habc hcop w =>
     globalny_klin_leibniza_ideal_iff ha hb habc hcop w,
   lokalny_vs_globalny_klin_separacja_3_13_16⟩

end LekcjaModulo.LabAbcGRH
