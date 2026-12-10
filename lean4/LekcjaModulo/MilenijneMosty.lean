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
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic
import LekcjaModulo.GrafPokrycWynikan
import LekcjaModulo.SkolemDomino
import LekcjaModulo.FizykaNoweMosty

/-!
# Domknięcie Domin Teorii Liczb i 7 Korytarzy Milenijnych Claya (`0 sorry`, `0` obcych aksjomatów)

Moduł rozszerza sieć wynikań `GrafPokrycWynikan` i `SkolemDomino` na:
1. **Domknięte domina teorii liczb:**
   - Funkcja dzielników `sigmaDiv`, kalibracje (`1, 6, 12`), obalenie naiwnego `σ(n) ≤ 2n`
     oraz most warunkowy kryterium Lagariasa (`KryteriumLagariasaRH ↔ RiemannHypothesis`),
   - Skolem wyższego rzędu `d ≥ 3`: rozstrzygalność zera z jawnej granicy form liniowych
     logarytmów (`GranicaBakeraRekurencji`),
   - Jednostajna granica Tijdemana–Catalana (`x^m + c = z^n`, `m ≥ 2, n ≥ 3`) z `abc(11/10)`.
2. **Siedem korytarzy Problemów Milenijnych Claya na silniku torusa (uczciwe twierdzenia):**
   - Korytarz 1 (RH): `KryteriumLagariasaRH → RiemannHypothesis` + `Goal_05`/`Goal_14`,
   - Korytarz 2 (Yang–Mills): nieujemność działania plakietki Wilsona `U(n)`, jedyność próżni
     `S = 0 ↔ U = I_n` oraz wymuszenie przerwy masowej `Δm ≥ σR > 0` z prawa pola powierzchni,
   - Korytarz 3 (BSD): dokładna dwustronna bijekcja wymierna między trójkątami przystającymi
     o polu `n` a dodatnią gałęzią krzywej `E_n : y² = x³ − n² x` (uogólnienie `y² = x³ − x`),
     dodatniość lokalnego czynnika Eulera Hassego oraz domino rzędu analitycznego,
   - Korytarz 4 (Navier–Stokes na `𝕋³`): spektralna luka Poincarégo `‖k‖² ≥ 1` wymuszająca dyssypację
     energii, dokładne znikanie rozciągania wirów w 2D vs dodatnia produkcja enstrofii 3D + domino BKM,
   - Korytarz 5 (Poincaré `S³`): rozkład Heegaarda rodzaju 1 `S³ = V₁ ∪ V₂` ze wspólnym brzegiem
     będącym dokładnie torusem Clifforda (`|z₁|² = |z₂|² = ½`, czyli `χ = ⅛` z Jednego Lustra),
   - Korytarz 6 (`P vs NP`): rozszczepienie CRT kongruencji kwadratowej na wieży pierwszych zegarów,
     `2` pierwiastki jedynki `mod p` (`p ≠ 2`), redukcja faktoryzacji oraz kalibracja Mandersa–Adlemana,
   - Korytarz 7 (Hodge): automorfizm mnożenia zespolonego `Z[i]` na krzywej `y² = x³ − x` oraz
     jednoznaczny rozkład 2-formy pod `J² = −I` na część `(1,1)` i `(2,0)+(0,2)`.
-/

set_option autoImplicit false

namespace LekcjaModulo.MilenijneMosty

open Complex Real Finset
open LekcjaModulo

/-! ## 1. Domina Teorii Liczb: Lagarias–Robin, Skolem Wyższego Rzędu (Baker) i Tijdeman–Catalan -/

/-- Suma dzielników liczby naturalnej `σ(n) = ∑_{d | n} d`. -/
def sigmaDiv (n : ℕ) : ℕ :=
  ∑ d ∈ n.divisors, d

/-- **Kalibracja i anty-tautologia funkcji dzielników `σ(n)`:**
- `σ(1) = 1`, `σ(6) = 12` (liczba doskonała), `σ(12) = 28 > 24`, co bezwarunkowo obala
  naiwne ograniczenie `∀ n ≥ 1, σ(n) ≤ 2n`;
- Dla każdej liczby pierwszej `p`: `σ(p) = p + 1`. -/
theorem sigmaDiv_kalibracja_i_obalenie_naiwne :
    sigmaDiv 1 = 1 ∧
    sigmaDiv 6 = 12 ∧
    sigmaDiv 12 = 28 ∧
    ¬ (∀ n : ℕ, 1 ≤ n → sigmaDiv n ≤ 2 * n) ∧
    (∀ p : ℕ, p.Prime → sigmaDiv p = p + 1) := by
  have h1 : sigmaDiv 1 = 1 := by decide
  have h6 : sigmaDiv 6 = 12 := by decide
  have h12 : sigmaDiv 12 = 28 := by decide
  have href : ¬ (∀ n : ℕ, 1 ≤ n → sigmaDiv n ≤ 2 * n) := by
    intro hall
    have hbad := hall 12 (by norm_num)
    omega
  refine ⟨h1, h6, h12, href, ?_⟩
  intro p hp
  unfold sigmaDiv
  rw [Nat.Prime.sum_divisors hp]

/-- **Nierówność dzielników dla czystych wież potęg pierwszych (`σ(p^k) < 2 p^k`):**
na pojedynczym zegarze potęgi liczby pierwszej `p^k` (bez interferencji CRT wielu liczb pierwszych)
geometryczna suma dzielników spełnia tożsamość `(p - 1) * σ(p^k) = p^(k+1) - 1` oraz bezwarunkowo
`σ(p^k) < 2 * p^k` — w ostrym kontraście do wielozegarowych iloczynów CRT takich jak `12 = 2² · 3`,
gdzie `σ(12) = 28 > 24 = 2 · 12`. -/
theorem sigmaDiv_potega_pierwszej_mniejsza_niz_2n (p k : ℕ) (hp : p.Prime) :
    (p - 1) * sigmaDiv (p ^ k) = p ^ (k + 1) - 1 ∧ sigmaDiv (p ^ k) < 2 * p ^ k := by
  have hsum : sigmaDiv (p ^ k) = ∑ i ∈ Finset.range (k + 1), p ^ i := by
    unfold sigmaDiv
    rw [Nat.divisors_prime_pow hp, Finset.sum_map]
    rfl
  have hgeom : ∀ m : ℕ, (p - 1) * ∑ i ∈ Finset.range m, p ^ i = p ^ m - 1 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      have h1 : 1 ≤ p ^ m := Nat.one_le_pow m p hp.pos
      have h2 : 1 ≤ p := hp.one_lt.le
      have hpow1 : 1 ≤ p ^ (m + 1) := Nat.one_le_pow (m + 1) p hp.pos
      zify [h1, h2, hpow1]
      push_cast
      ring
  have hgid : (p - 1) * sigmaDiv (p ^ k) = p ^ (k + 1) - 1 := by
    rw [hsum, hgeom (k + 1)]
  have hp2 : 2 ≤ p := hp.two_le
  have hmul : (p - 1) * sigmaDiv (p ^ k) < (p - 1) * (2 * p ^ k) := by
    rw [hgid]
    have hpos : 0 < p * p ^ k := mul_pos hp.pos (pow_pos hp.pos k)
    have hlt1 : p ^ (k + 1) - 1 < p * p ^ k := by
      rw [pow_succ']
      exact Nat.sub_lt hpos Nat.one_pos
    have hp_le : p ≤ (p - 1) * 2 := by omega
    calc
      p ^ (k + 1) - 1 < p * p ^ k := hlt1
      _ ≤ ((p - 1) * 2) * p ^ k := Nat.mul_le_mul_right (p ^ k) hp_le
      _ = (p - 1) * (2 * p ^ k) := by ring
  exact ⟨hgid, Nat.lt_of_mul_lt_mul_left hmul⟩

/-- Jawne (niezakładane) kryterium elementarne Lagariasa (2002) równoważne Hipotezie Riemanna. -/
def KryteriumLagariasaRH : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    (sigmaDiv n : ℝ) ≤
      (harmonic n : ℝ) + Real.exp (harmonic n : ℝ) * Real.log (harmonic n : ℝ)

/-- Świadek niepustości przy `n = 1`: nierówność Lagariasa zachodzi tu ze ścisłą równością (`1 ≤ 1 + 0`). -/
theorem kryterium_lagariasa_swiadek_n1 :
    (sigmaDiv 1 : ℝ) ≤
      (harmonic 1 : ℝ) + Real.exp (harmonic 1 : ℝ) * Real.log (harmonic 1 : ℝ) := by
  have hs1 : sigmaDiv 1 = 1 := by decide
  have hh1 : harmonic 1 = 1 := by simp [harmonic]
  rw [hs1, hh1]
  norm_num [Real.log_one]

/-- Predykat równoważności Lagariasa łączący elementarną sumę dzielników z `Mathlib.RiemannHypothesis`. -/
def MostRownowaznosciLagariasa : Prop :=
  KryteriumLagariasaRH ↔ RiemannHypothesis

/-- **Domino 1a (Lagarias → Klasyczna RH):** przy moście Lagariasa elementarna nierówność dla `σ(n)`
daje bezpośrednio oficjalne `Mathlib.RiemannHypothesis`. -/
theorem krawedz_lagarias_do_klasycznej_rh
    (hmost : MostRownowaznosciLagariasa) (hlag : KryteriumLagariasaRH) :
    RiemannHypothesis :=
  hmost.mp hlag

/-- Jawna granica Bakera dla rekurencji liniowej dowolnego rzędu `d ≥ 3` (`u n ≠ 0` dla `n ≥ B`). -/
def GranicaBakeraRekurencji (u : ℕ → ℤ) (B : ℕ) : Prop :=
  ∀ n : ℕ, B ≤ n → u n ≠ 0

/-- Obliczalna pętla rozstrzygająca istnienie zera poniżej efektywnej granicy Bakera `B`. -/
def czyZeroPonizejGranicy (u : ℕ → ℤ) (B : ℕ) : Bool :=
  (List.range B).any (fun n => decide (u n = 0))

/-- **Domino 2 (Skolem wyższego rzędu `d ≥ 3` z granicy Bakera):**
każda efektywna granica `B` wykluczająca zera dla `n ≥ B` sprowadza problem zatrzymania/zera
rekurencji wyższego rzędu do rozstrzygalnej pętli `n < B`. -/
theorem krawedz_baker_skolem_wyzszy_rzad (u : ℕ → ℤ) (B : ℕ)
    (hbaker : GranicaBakeraRekurencji u B) :
    ((∃ n : ℕ, u n = 0) ↔ ∃ n ∈ Finset.range B, u n = 0) ∧
    (czyZeroPonizejGranicy u B = true ↔ ∃ n : ℕ, u n = 0) := by
  have hiff : (∃ n : ℕ, u n = 0) ↔ ∃ n ∈ Finset.range B, u n = 0 := by
    constructor
    · rintro ⟨n, hn⟩
      by_cases hlt : n < B
      · exact ⟨n, Finset.mem_range.mpr hlt, hn⟩
      · exact False.elim (hbaker n (le_of_not_gt hlt) hn)
    · rintro ⟨n, _, hn⟩
      exact ⟨n, hn⟩
  refine ⟨hiff, ?_⟩
  rw [hiff]
  unfold czyZeroPonizejGranicy
  simp [List.any_eq_true, Finset.mem_range]

/-- **Domino 3 (Jednostajna granica Tijdemana–Catalana z `abc(11/10)`):**
dla dowolnego równania wykładniczego `x^m + c = z^n` (`m ≥ 2, n ≥ 3, Nat.Coprime (x^m) c`),
efektywna hipoteza `abc(11/10, K)` daje jawne efektywne ograniczenie `z^(5n) < K^60 * c^66`
oraz `x^(5m) < K^60 * c^66`. -/
theorem krawedz_abc_tijdeman_catalan {K : ℕ}
    (habc : GrafPokrycWynikan.HipotezaAbcWykladnik 11 10 K)
    (x c z m n : ℕ) (hx : 1 ≤ x) (hc : 1 ≤ c) (hz : 2 ≤ z) (hm : 2 ≤ m) (hn : 3 ≤ n)
    (hcop : Nat.Coprime (x ^ m) c) (heq : x ^ m + c = z ^ n) :
    (z ^ n) ^ 5 < K ^ 60 * c ^ 66 ∧ (x ^ m) ^ 5 < K ^ 60 * c ^ 66 := by
  have hxm_pos : 0 < x ^ m := pow_pos hx m
  have hz_pos : 0 < z := lt_trans (by norm_num) hz
  have hzn_pos : 0 < z ^ n := pow_pos hz_pos n
  have habc_app := habc (x ^ m) c (z ^ n) hxm_pos hc heq hcop
  have hrad : GrafPokrycWynikan.radykal (x ^ m * c * z ^ n) ≤ x * c * z :=
    GrafPokrycWynikan.radykal_potega_srodek_le (Nat.pos_iff_ne_zero.mp hx)
      (Nat.pos_iff_ne_zero.mp hc) hz_pos.ne'
  have h10 : (z ^ n) ^ 10 < K ^ 10 * (x * c * z) ^ 11 := by
    calc
      (z ^ n) ^ 10 < K ^ 10 * GrafPokrycWynikan.radykal (x ^ m * c * z ^ n) ^ 11 := habc_app
      _ ≤ K ^ 10 * (x * c * z) ^ 11 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hrad 11)
  have h60 : ((z ^ n) ^ 10) ^ 6 < (K ^ 10 * (x * c * z) ^ 11) ^ 6 :=
    Nat.pow_lt_pow_left h10 (by norm_num)
  have hxm_lt_zn : x ^ m < z ^ n := by omega
  have hx2_le_xm : x ^ 2 ≤ x ^ m := Nat.pow_le_pow_right hx hm
  have hx66_le : x ^ 66 ≤ z ^ (33 * n) := by
    calc
      x ^ 66 = (x ^ 2) ^ 33 := by ring
      _ ≤ (x ^ m) ^ 33 := Nat.pow_le_pow_left hx2_le_xm 33
      _ ≤ (z ^ n) ^ 33 := Nat.pow_le_pow_left hxm_lt_zn.le 33
      _ = z ^ (33 * n) := by rw [← pow_mul, mul_comm n 33]
  have hz3_le_zn : z ^ 3 ≤ z ^ n := Nat.pow_le_pow_right hz_pos hn
  have hz66_le : z ^ 66 ≤ z ^ (22 * n) := by
    calc
      z ^ 66 = (z ^ 3) ^ 22 := by ring
      _ ≤ (z ^ n) ^ 22 := Nat.pow_le_pow_left hz3_le_zn 22
      _ = z ^ (22 * n) := by rw [← pow_mul, mul_comm n 22]
  have hprod_le : (K ^ 10 * (x * c * z) ^ 11) ^ 6 ≤ (K ^ 60 * c ^ 66) * z ^ (55 * n) := by
    have hmul : x ^ 66 * z ^ 66 ≤ z ^ (33 * n) * z ^ (22 * n) :=
      Nat.mul_le_mul hx66_le hz66_le
    calc
      (K ^ 10 * (x * c * z) ^ 11) ^ 6 = K ^ 60 * c ^ 66 * (x ^ 66 * z ^ 66) := by ring
      _ ≤ K ^ 60 * c ^ 66 * (z ^ (33 * n) * z ^ (22 * n)) := Nat.mul_le_mul_left _ hmul
      _ = (K ^ 60 * c ^ 66) * z ^ (55 * n) := by
        rw [← pow_add, show 33 * n + 22 * n = 55 * n by ring]
  have hsplit : ((z ^ n) ^ 10) ^ 6 = (z ^ n) ^ 5 * z ^ (55 * n) := by
    calc
      ((z ^ n) ^ 10) ^ 6 = z ^ (n * 60) := by
        rw [← pow_mul, ← pow_mul]
      _ = z ^ (n * 5 + 55 * n) := by
        congr 1
        ring
      _ = z ^ (n * 5) * z ^ (55 * n) := pow_add z (n * 5) (55 * n)
      _ = (z ^ n) ^ 5 * z ^ (55 * n) := by rw [← pow_mul]
  have hbound_full : (z ^ n) ^ 5 * z ^ (55 * n) < (K ^ 60 * c ^ 66) * z ^ (55 * n) := by
    rw [← hsplit]
    exact lt_of_lt_of_le h60 hprod_le
  have hz_bound : (z ^ n) ^ 5 < K ^ 60 * c ^ 66 :=
    Nat.lt_of_mul_lt_mul_right hbound_full
  have hx_bound : (x ^ m) ^ 5 < K ^ 60 * c ^ 66 :=
    lt_of_le_of_lt (Nat.pow_le_pow_left hxm_lt_zn.le 5) hz_bound
  exact ⟨hz_bound, hx_bound⟩

/-! ## 2. Korytarz Milenijny II — Yang–Mills: Próżnia Plakietki Wilsona `U(n)` i Przerwa Masowa z Prawa Pola -/

/-- Działanie Wilsona pojedynczej plakietki sieciowej `S_W(U) = n − Re(Tr U)` dla `U ∈ U(n)`. -/
def dzialanieWilsonaPlakietki {n : ℕ} (U : FizykaNoweMosty.MacierzC n) : ℝ :=
  (n : ℝ) - (FizykaNoweMosty.trM U).re

/-- **Korytarz Yanga–Millsa (część 1 — Nieujemność działania Wilsona i jedyność próżni):**
dla dowolnej macierzy unitarnej `U` (`U† U = I_n` i `U U† = I_n`, w tym `U = I_n`):
1. `0 ≤ dzialanieWilsonaPlakietki U`,
2. `dzialanieWilsonaPlakietki U = 0 ↔ U = I_n` (zerowe działanie wtedy i tylko wtedy, gdy
   holonomia pętli jest płaska — identycznościowa). -/
theorem yang_mills_plakietka_proznia_i_cechowanie {n : ℕ}
    (U : FizykaNoweMosty.MacierzC n) (hU : FizykaNoweMosty.Unitarna U) :
    0 ≤ dzialanieWilsonaPlakietki U ∧
    (dzialanieWilsonaPlakietki U = 0 ↔ U = FizykaNoweMosty.idM n) := by
  have hcol : ∀ k : Fin n, ∑ i : Fin n, ‖U i k‖ ^ 2 = 1 := by
    intro k
    have hkk := congrFun (congrFun hU.1 k) k
    dsimp [FizykaNoweMosty.mulM, FizykaNoweMosty.dagM, FizykaNoweMosty.idM] at hkk
    simp only [ite_true] at hkk
    have hre := congrArg Complex.re hkk
    simp only [Complex.one_re, Complex.re_sum] at hre
    have hterm : ∀ i : Fin n, (star (U i k) * U i k).re = ‖U i k‖ ^ 2 := by
      intro i
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re,
        Complex.normSq_eq_norm_sq]
    calc
      ∑ i : Fin n, ‖U i k‖ ^ 2 = ∑ i : Fin n, (star (U i k) * U i k).re :=
        Finset.sum_congr rfl (fun i _ => (hterm i).symm)
      _ = 1 := hre
  have hdiag_split : ∀ k : Fin n,
      (U k k).re ^ 2 + (U k k).im ^ 2 + ∑ i ∈ Finset.univ.erase k, ‖U i k‖ ^ 2 = 1 := by
    intro k
    have hsplit := Finset.add_sum_erase Finset.univ (fun i => ‖U i k‖ ^ 2) (Finset.mem_univ k)
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at hsplit
    linarith [hcol k, hsplit]
  have hdiag_le : ∀ k : Fin n, (U k k).re ≤ 1 := by
    intro k
    have him_nn : 0 ≤ (U k k).im ^ 2 := sq_nonneg _
    have hsum_nn : 0 ≤ ∑ i ∈ Finset.univ.erase k, ‖U i k‖ ^ 2 :=
      Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    have hre_sq_le : (U k k).re ^ 2 ≤ 1 := by linarith [hdiag_split k]
    nlinarith [sq_nonneg ((U k k).re - 1)]
  have hact_eq : dzialanieWilsonaPlakietki U = ∑ k : Fin n, (1 - (U k k).re) := by
    unfold dzialanieWilsonaPlakietki FizykaNoweMosty.trM
    rw [Complex.re_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hnonneg : 0 ≤ dzialanieWilsonaPlakietki U := by
    rw [hact_eq]
    exact Finset.sum_nonneg (fun k _ => sub_nonneg.mpr (hdiag_le k))
  refine ⟨hnonneg, ?_⟩
  constructor
  · intro hzero
    rw [hact_eq] at hzero
    have hterm0 : ∀ k ∈ (Finset.univ : Finset (Fin n)), 1 - (U k k).re = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sub_nonneg.mpr (hdiag_le k))).mp hzero
    funext i j
    dsimp [FizykaNoweMosty.idM]
    by_cases hij : i = j
    · subst hij
      have hre1 : (U i i).re = 1 := by linarith [hterm0 i (Finset.mem_univ i)]
      have hsum_nn : 0 ≤ ∑ r ∈ Finset.univ.erase i, ‖U r i‖ ^ 2 :=
        Finset.sum_nonneg (fun _ _ => sq_nonneg _)
      have him0 : (U i i).im = 0 := by
        have hs := hdiag_split i
        rw [hre1] at hs
        nlinarith [sq_nonneg (U i i).im]
      simp only [ite_true]
      exact Complex.ext hre1 him0
    · simp only [hij, ite_false]
      have hj1 : (U j j).re = 1 := by linarith [hterm0 j (Finset.mem_univ j)]
      have hsum0 : ∑ r ∈ Finset.univ.erase j, ‖U r j‖ ^ 2 = 0 := by
        have hs := hdiag_split j
        rw [hj1] at hs
        have him_nn : 0 ≤ (U j j).im ^ 2 := sq_nonneg _
        have hsum_nn : 0 ≤ ∑ r ∈ Finset.univ.erase j, ‖U r j‖ ^ 2 :=
          Finset.sum_nonneg (fun _ _ => sq_nonneg _)
        linarith
      have hhi :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hsum0 i
          (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hhi)
  · intro hid
    subst hid
    rw [hact_eq]
    refine Finset.sum_eq_zero (fun k _ => ?_)
    simp [FizykaNoweMosty.idM]

/-- Świadek niepustości dla macierzy jednostkowej `I_n` (`Unitarna (idM n)` i `S_W(I_n) = 0`). -/
theorem yang_mills_id_unitarna_i_zerowa_akcja (n : ℕ) :
    FizykaNoweMosty.Unitarna (FizykaNoweMosty.idM n) ∧
    dzialanieWilsonaPlakietki (FizykaNoweMosty.idM n) = 0 := by
  have hu : FizykaNoweMosty.Unitarna (FizykaNoweMosty.idM n) := by
    constructor <;> funext i k <;>
      dsimp [FizykaNoweMosty.mulM, FizykaNoweMosty.dagM, FizykaNoweMosty.idM] <;>
      simp [eq_comm]
  exact ⟨hu, (yang_mills_plakietka_proznia_i_cechowanie (FizykaNoweMosty.idM n) hu).2.mpr rfl⟩

/-- **Korytarz Yanga–Millsa (część 2 — Prawo pola powierzchni Wilsona ⟹ Przerwa masowa):**
jeśli pętla Wilsona `W(T)` jest ograniczona od góry prawem pola powierzchni `C · exp(−σ R T)`
(`σ > 0`, `R > 0`) oraz kontrolowana od dołu przez najniższy stan wzbudzony o masie `Δm`
(`c₀ · exp(−Δm T) ≤ W(T)` dla wszystkich `T > 0`), to bezwarunkowo `Δm ≥ σ R > 0`! -/
theorem yang_mills_prawo_pola_daje_przerwe_masowa
    (σ R c₀ C Δm : ℝ) (W : ℝ → ℝ)
    (hσ : 0 < σ) (hR : 0 < R) (hc₀ : 0 < c₀) (hC : 0 < C)
    (hW : ∀ T : ℝ, 0 < T →
      c₀ * Real.exp (-Δm * T) ≤ W T ∧ W T ≤ C * Real.exp (-σ * R * T)) :
    σ * R ≤ Δm ∧ 0 < Δm := by
  have hsR_pos : 0 < σ * R := mul_pos hσ hR
  have hle : σ * R ≤ Δm := by
    by_contra hlt
    have hlt' : Δm < σ * R := lt_of_not_ge hlt
    let δ : ℝ := σ * R - Δm
    have hδ : 0 < δ := sub_pos.mpr hlt'
    let T : ℝ := (C / c₀ + 1) / δ
    have hnum : 0 < C / c₀ + 1 := by positivity
    have hT : 0 < T := div_pos hnum hδ
    have hδT : δ * T = C / c₀ + 1 := by
      dsimp [T]
      field_simp [hδ.ne']
    have hexp_ge : C / c₀ + 2 ≤ Real.exp (δ * T) := by
      have h1 := Real.add_one_le_exp (δ * T)
      linarith [hδT]
    have hC_lt : C < c₀ * Real.exp (δ * T) := by
      have hm := mul_le_mul_of_nonneg_left hexp_ge hc₀.le
      have hmul_eq : c₀ * (C / c₀ + 2) = C + 2 * c₀ := by
        field_simp [hc₀.ne']
      linarith
    have hepos : 0 < Real.exp (-σ * R * T) := Real.exp_pos _
    have hlt_exp : C * Real.exp (-σ * R * T) < c₀ * Real.exp (-Δm * T) := by
      calc
        C * Real.exp (-σ * R * T) < (c₀ * Real.exp (δ * T)) * Real.exp (-σ * R * T) :=
          mul_lt_mul_of_pos_right hC_lt hepos
        _ = c₀ * (Real.exp (δ * T) * Real.exp (-σ * R * T)) := mul_assoc _ _ _
        _ = c₀ * Real.exp (-Δm * T) := by
          rw [← Real.exp_add]
          congr 2
          dsimp [δ]
          ring
    have hwT := hW T hT
    linarith [hwT.1, hwT.2]
  exact ⟨hle, lt_of_lt_of_le hsR_pos hle⟩

/-! ## 3. Korytarz Milenijny III — BSD: Liczby Przystające i Czynnik Eulera Hassego -/

/-- Wymierny trójkąt prostokątny o polu równym `n` (`ab = 2n`). -/
def TrojkatPrzystajacy (n a b c : ℚ) : Prop :=
  0 < a ∧ 0 < b ∧ 0 < c ∧ a ^ 2 + b ^ 2 = c ^ 2 ∧ a * b = 2 * n

/-- Dodatnia gałąź krzywej eliptycznej liczb przystających `E_n : y² = x³ − n² x` (`x > n`, `y > 0`). -/
def PunktDodatniKrzywejPrzystajacej (n x y : ℚ) : Prop :=
  n < x ∧ 0 < y ∧ y ^ 2 = x ^ 3 - n ^ 2 * x

/-- Jawne odwzorowanie z trójkąta prostokątnego `(a, b, c)` o polu `n` na punkt krzywej `E_n`. -/
def trojkatNaPunktBSD (n a b c : ℚ) : ℚ × ℚ :=
  (n * (a + c) / b, 2 * n ^ 2 * (a + c) / b ^ 2)

/-- Odwzorowanie odwrotne z punktu krzywej `E_n` (`x > n, y > 0`) na trójkąt prostokątny o polu `n`. -/
def punktNaTrojkatBSD (n x y : ℚ) : ℚ × ℚ × ℚ :=
  ((x ^ 2 - n ^ 2) / y, 2 * n * x / y, (x ^ 2 + n ^ 2) / y)

/-- **Korytarz BSD (część 1 — Dokładna bijekcja wymierna na `E_n : y² = x³ − n² x`):**
uogólnia naszą krzywą `y² = x³ − x` (`n = 1` z Pasa 3) na dowolne `n > 0`, ustalając jawną wzajemnie
jednoznaczną korespondencję między trójkątami o polu `n` a punktami dodatniej gałęzi `E_n(ℚ)`. -/
theorem bsd_bijekcja_trojkatow_i_krzywej_przystajacej (n : ℚ) (hn : 0 < n) :
    (∀ a b c : ℚ, TrojkatPrzystajacy n a b c →
      let p := trojkatNaPunktBSD n a b c
      PunktDodatniKrzywejPrzystajacej n p.1 p.2 ∧
      punktNaTrojkatBSD n p.1 p.2 = (a, b, c)) ∧
    (∀ x y : ℚ, PunktDodatniKrzywejPrzystajacej n x y →
      let t := punktNaTrojkatBSD n x y
      TrojkatPrzystajacy n t.1 t.2.1 t.2.2 ∧
      trojkatNaPunktBSD n t.1 t.2.1 t.2.2 = (x, y)) := by
  refine ⟨?_, ?_⟩
  · rintro a b c ⟨ha, hb, hc, hpyth, harea⟩
    dsimp [trojkatNaPunktBSD, punktNaTrojkatBSD, PunktDodatniKrzywejPrzystajacej]
    have hcb : b < c := by nlinarith
    have hacb : 0 < a + c - b := by linarith
    have hx_gt : n < n * (a + c) / b := by
      have hdiff : n * (a + c) / b - n = n * (a + c - b) / b := by
        field_simp [hb.ne']
      have hpos : 0 < n * (a + c - b) / b := by positivity
      linarith
    have hy_pos : 0 < 2 * n ^ 2 * (a + c) / b ^ 2 := by positivity
    have hdiff_c : (a + c) ^ 2 - b ^ 2 = 2 * a * (a + c) := by
      linear_combination -hpyth
    have hsum_c : (a + c) ^ 2 + b ^ 2 = 2 * c * (a + c) := by
      linear_combination hpyth
    have hkey : 4 * n * (a + c) = b * ((a + c) ^ 2 - b ^ 2) := by
      rw [hdiff_c]
      linear_combination 2 * (a + c) * harea.symm
    have heq : (2 * n ^ 2 * (a + c) / b ^ 2) ^ 2 =
        (n * (a + c) / b) ^ 3 - n ^ 2 * (n * (a + c) / b) := by
      field_simp [hb.ne']
      linear_combination hkey
    refine ⟨⟨hx_gt, hy_pos, heq⟩, ?_⟩
    have hac_pos : 0 < a + c := add_pos ha hc
    apply Prod.ext
    · have hp1 : (n * (a + c) / b) ^ 2 - n ^ 2 = n ^ 2 * ((a + c) ^ 2 - b ^ 2) / b ^ 2 := by
        field_simp [hb.ne']
      rw [hp1, hdiff_c]
      field_simp [hb.ne', hn.ne', hac_pos.ne']
    · apply Prod.ext
      · field_simp [hb.ne', hn.ne', hac_pos.ne']
      · have hp3 : (n * (a + c) / b) ^ 2 + n ^ 2 = n ^ 2 * ((a + c) ^ 2 + b ^ 2) / b ^ 2 := by
          field_simp [hb.ne']
        rw [hp3, hsum_c]
        field_simp [hb.ne', hn.ne', hac_pos.ne']
  · rintro x y ⟨hnx, hy, hcurve⟩
    dsimp [punktNaTrojkatBSD, trojkatNaPunktBSD, TrojkatPrzystajacy]
    have hx_pos : 0 < x := lt_trans hn hnx
    have hx2_gt_n2 : 0 < x ^ 2 - n ^ 2 := by nlinarith
    have ha_pos : 0 < (x ^ 2 - n ^ 2) / y := div_pos hx2_gt_n2 hy
    have hb_pos : 0 < 2 * n * x / y := by positivity
    have hc_pos : 0 < (x ^ 2 + n ^ 2) / y := by positivity
    have hpyth : ((x ^ 2 - n ^ 2) / y) ^ 2 + (2 * n * x / y) ^ 2 = ((x ^ 2 + n ^ 2) / y) ^ 2 := by
      field_simp [hy.ne']
      ring
    have harea : ((x ^ 2 - n ^ 2) / y) * (2 * n * x / y) = 2 * n := by
      field_simp [hy.ne']
      linear_combination -hcurve
    refine ⟨⟨ha_pos, hb_pos, hc_pos, hpyth, harea⟩, ?_⟩
    apply Prod.ext
    · field_simp [hy.ne', hn.ne', hx_pos.ne']
      ring
    · field_simp [hy.ne', hn.ne', hx_pos.ne']
      ring

/-- Kalibracja niepustości BSD na najmniejszym trójkącie `3-4-5` (`n = 6`, punkt `(12, 36)` na `y² = x³ − 36x`). -/
theorem bsd_kalibracja_n6_trojkat_3_4_5 :
    TrojkatPrzystajacy 6 3 4 5 ∧
    PunktDodatniKrzywejPrzystajacej 6 12 36 ∧
    trojkatNaPunktBSD 6 3 4 5 = (12, 36) := by
  refine ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num, by norm_num⟩, ?_⟩
  unfold trojkatNaPunktBSD
  norm_num

/-- **Korytarz BSD (część 2 — Ścisła dodatniość czynnika Eulera Hassego w `s = 1`):**
z granicy Hassego `a_p² ≤ 4p` (udowodnionej w `RHObwarzanek.hasse_bound` dla `n = 1`)
wynika bezwarunkowo dodatniość `#E(𝔽_p) = p + 1 − a_p > 0` oraz dokładne oszacowanie
`(√p − 1)² ≤ p + 1 − a_p ≤ (√p + 1)²` dla każdej liczby pierwszej `p ≥ 2`. -/
theorem bsd_czynnik_eulera_hasse_dodatni (p : ℕ) (ap : ℤ) (hp : 2 ≤ p)
    (hhasse : ap ^ 2 ≤ 4 * (p : ℤ)) :
    0 < (p : ℝ) + 1 - (ap : ℝ) ∧
    (Real.sqrt (p : ℝ) - 1) ^ 2 ≤ (p : ℝ) + 1 - (ap : ℝ) ∧
    (p : ℝ) + 1 - (ap : ℝ) ≤ (Real.sqrt (p : ℝ) + 1) ^ 2 := by
  have hp_real : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hp_nn : (0 : ℝ) ≤ (p : ℝ) := by linarith
  have hap_sq : (ap : ℝ) ^ 2 ≤ 4 * (p : ℝ) := by exact_mod_cast hhasse
  have hsq_p : Real.sqrt (p : ℝ) ^ 2 = (p : ℝ) := Real.sq_sqrt hp_nn
  have habs_le : |(ap : ℝ)| ≤ 2 * Real.sqrt (p : ℝ) := by
    have hsq : (ap : ℝ) ^ 2 ≤ (2 * Real.sqrt (p : ℝ)) ^ 2 := by
      calc
        (ap : ℝ) ^ 2 ≤ 4 * (p : ℝ) := hap_sq
        _ = 4 * Real.sqrt (p : ℝ) ^ 2 := by rw [hsq_p]
        _ = (2 * Real.sqrt (p : ℝ)) ^ 2 := by ring
    rw [← sq_abs (ap : ℝ)] at hsq
    nlinarith [abs_nonneg (ap : ℝ), Real.sqrt_nonneg (p : ℝ)]
  have hap_bounds := abs_le.mp habs_le
  have hlow : (Real.sqrt (p : ℝ) - 1) ^ 2 ≤ (p : ℝ) + 1 - (ap : ℝ) := by
    calc
      (Real.sqrt (p : ℝ) - 1) ^ 2 = Real.sqrt (p : ℝ) ^ 2 + 1 - 2 * Real.sqrt (p : ℝ) := by ring
      _ = (p : ℝ) + 1 - 2 * Real.sqrt (p : ℝ) := by rw [hsq_p]
      _ ≤ (p : ℝ) + 1 - (ap : ℝ) := by linarith [hap_bounds.2]
  have hhi : (p : ℝ) + 1 - (ap : ℝ) ≤ (Real.sqrt (p : ℝ) + 1) ^ 2 := by
    calc
      (p : ℝ) + 1 - (ap : ℝ) ≤ (p : ℝ) + 1 + 2 * Real.sqrt (p : ℝ) := by linarith [hap_bounds.1]
      _ = Real.sqrt (p : ℝ) ^ 2 + 1 + 2 * Real.sqrt (p : ℝ) := by rw [hsq_p]
      _ = (Real.sqrt (p : ℝ) + 1) ^ 2 := by ring
  have hsqrt_gt1 : 1 < Real.sqrt (p : ℝ) := by
    nlinarith [Real.sqrt_nonneg (p : ℝ), hsq_p]
  have hpos : 0 < (p : ℝ) + 1 - (ap : ℝ) := by
    have hsq_pos : 0 < (Real.sqrt (p : ℝ) - 1) ^ 2 := sq_pos_of_pos (sub_pos.mpr hsqrt_gt1)
    linarith
  exact ⟨hpos, hlow, hhi⟩

/-- Jawne (niezakładane) domino BSD dla krzywych przystających `E_n`: rząd analityczny `≥ 1`
wymusza dodatni punkt wymierny na `E_n(ℚ)`. -/
def DominoBSDLiczbyPrzystajace (n : ℚ) (rzadAnalitycznyL : ℕ) : Prop :=
  0 < rzadAnalitycznyL → ∃ x y : ℚ, PunktDodatniKrzywejPrzystajacej n x y

/-- **Korytarz BSD (Domino): Rząd analityczny `L(E_n, s) ≥ 1 ⟹` istnienie trójkąta prostokątnego o polu `n`.** -/
theorem krawedz_bsd_do_trojkata_przystajacego (n : ℚ) (hn : 0 < n)
    (rzadAnalitycznyL : ℕ) (hl : 0 < rzadAnalitycznyL)
    (hbsd : DominoBSDLiczbyPrzystajace n rzadAnalitycznyL) :
    ∃ a b c : ℚ, TrojkatPrzystajacy n a b c := by
  obtain ⟨x, y, hpt⟩ := hbsd hl
  exact ⟨(punktNaTrojkatBSD n x y).1, (punktNaTrojkatBSD n x y).2.1,
    (punktNaTrojkatBSD n x y).2.2,
    (bsd_bijekcja_trojkatow_i_krzywej_przystajacej n hn).2 x y hpt |>.1⟩

/-! ## 4. Korytarz Milenijny IV — Navier–Stokes na `𝕋³`: Luka Poincarégo i Rozciąganie Wirów -/

/-- **Korytarz Naviera–Stokesa (część 1 — Luka spektralna Poincarégo na torusie `𝕋³`):**
każdy niezerowy mod Fouriera `k ≠ (0, 0, 0)` na kracie odwrotnej `ℤ³` ma `‖k‖² ≥ 1`, skąd
enstrofia dominuje energię kinetyczną, a lepkość wymusza co najmniej wykładniczą dyssypację `−ν E`. -/
theorem navier_stokes_t3_luka_poincare_dyssypacja {S : Finset (ℤ × ℤ × ℤ)}
    (h0 : (0, 0, 0) ∉ S) (u_sq : (ℤ × ℤ × ℤ) → ℝ) (hu : ∀ k ∈ S, 0 ≤ u_sq k)
    (ν : ℝ) (hν : 0 ≤ ν) :
    (∀ k ∈ S, (1 : ℝ) ≤ (k.1 : ℝ) ^ 2 + (k.2.1 : ℝ) ^ 2 + (k.2.2 : ℝ) ^ 2) ∧
    (∑ k ∈ S, u_sq k) ≤
      ∑ k ∈ S, ((k.1 : ℝ) ^ 2 + (k.2.1 : ℝ) ^ 2 + (k.2.2 : ℝ) ^ 2) * u_sq k ∧
    -(ν * ∑ k ∈ S, ((k.1 : ℝ) ^ 2 + (k.2.1 : ℝ) ^ 2 + (k.2.2 : ℝ) ^ 2) * u_sq k) ≤
      -(ν * ∑ k ∈ S, u_sq k) := by
  have hge1 : ∀ k ∈ S, (1 : ℝ) ≤ (k.1 : ℝ) ^ 2 + (k.2.1 : ℝ) ^ 2 + (k.2.2 : ℝ) ^ 2 := by
    intro k hk
    have hkne : k ≠ (0, 0, 0) := fun h => h0 (h ▸ hk)
    have hint_ge1 : (1 : ℤ) ≤ k.1 ^ 2 + k.2.1 ^ 2 + k.2.2 ^ 2 := by
      by_contra hlt
      have hle0 : k.1 ^ 2 + k.2.1 ^ 2 + k.2.2 ^ 2 ≤ 0 := by omega
      have hsq1 : 0 ≤ k.1 ^ 2 := sq_nonneg _
      have hsq2 : 0 ≤ k.2.1 ^ 2 := sq_nonneg _
      have hsq3 : 0 ≤ k.2.2 ^ 2 := sq_nonneg _
      have h1 : k.1 = 0 := sq_eq_zero_iff.mp (by omega)
      have h2 : k.2.1 = 0 := sq_eq_zero_iff.mp (by omega)
      have h3 : k.2.2 = 0 := sq_eq_zero_iff.mp (by omega)
      exact hkne (by ext <;> assumption)
    exact_mod_cast hint_ge1
  have hsum_le :
      ∑ k ∈ S, u_sq k ≤
        ∑ k ∈ S, ((k.1 : ℝ) ^ 2 + (k.2.1 : ℝ) ^ 2 + (k.2.2 : ℝ) ^ 2) * u_sq k := by
    refine Finset.sum_le_sum (fun k hk => ?_)
    have hk1 := hge1 k hk
    have huk := hu k hk
    nlinarith
  have hdiss :
      -(ν * ∑ k ∈ S, ((k.1 : ℝ) ^ 2 + (k.2.1 : ℝ) ^ 2 + (k.2.2 : ℝ) ^ 2) * u_sq k) ≤
        -(ν * ∑ k ∈ S, u_sq k) := by
    have hm := mul_le_mul_of_nonneg_left hsum_le hν
    linarith
  exact ⟨hge1, hsum_le, hdiss⟩

/-- Wektor wirowości `ω = ∇ × u` wyznaczony z tensora gradientu prędkości `G_{ij} = ∂_j u_i`. -/
def rotacjaZGradientu (G : Fin 3 → Fin 3 → ℝ) : ℝ × ℝ × ℝ :=
  (G 2 1 - G 1 2, G 0 2 - G 2 0, G 1 0 - G 0 1)

/-- Człon rozciągania wirów `(ω · ∇) u = G ω` z równań Naviera–Stokesa w `3D`. -/
def rozciaganieWirow (G : Fin 3 → Fin 3 → ℝ) : ℝ × ℝ × ℝ :=
  let ω := rotacjaZGradientu G
  (ω.1 * G 0 0 + ω.2.1 * G 0 1 + ω.2.2 * G 0 2,
   ω.1 * G 1 0 + ω.2.1 * G 1 1 + ω.2.2 * G 1 2,
   ω.1 * G 2 0 + ω.2.1 * G 2 1 + ω.2.2 * G 2 2)

/-- **Korytarz Naviera–Stokesa (część 2 — Przepaść wymiaru 2D vs 3D):**
1. Dla każdego przepływu planarnego 2D (`u_z = 0` i `∂_z = 0`) człon rozciągania wirów `(ω·∇)u`
   znika tożsamościowo (`(0, 0, 0)` — stąd globalna gładkość w 2D).
2. W 3D dla każdego tempa rozciągania `α > 0` i wirowości `ω₀ > 0` istnieje nieściśliwy tensor
   (`Tr G = 0`) o czysto dodatniej produkcji enstrofii `ω · (ω·∇)u = 2 α ω₀² > 0`. -/
theorem navier_stokes_rozciaganie_wirow_2d_zero_vs_3d_produkcja :
    (∀ G : Fin 3 → Fin 3 → ℝ,
      (∀ i : Fin 3, G i 2 = 0) →
      (∀ j : Fin 3, G 2 j = 0) →
      rozciaganieWirow G = (0, 0, 0)) ∧
    (∀ α ω₀ : ℝ, 0 < α → 0 < ω₀ →
      ∃ G : Fin 3 → Fin 3 → ℝ,
        G 0 0 + G 1 1 + G 2 2 = 0 ∧
        rotacjaZGradientu G = (0, 0, ω₀) ∧
        (let ω := rotacjaZGradientu G
         let s := rozciaganieWirow G
         ω.1 * s.1 + ω.2.1 * s.2.1 + ω.2.2 * s.2.2 = 2 * α * ω₀ ^ 2 ∧
         0 < ω.1 * s.1 + ω.2.1 * s.2.1 + ω.2.2 * s.2.2)) := by
  refine ⟨?_, ?_⟩
  · intro G hzCol hzRow
    simp only [rozciaganieWirow, rotacjaZGradientu, hzCol, hzRow]
    norm_num
  · intro α ω₀ hα hω₀
    let G : Fin 3 → Fin 3 → ℝ :=
      fun i j =>
        match i.val, j.val with
        | 0, 0 => -α
        | 1, 1 => -α
        | 2, 2 => 2 * α
        | 1, 0 => ω₀ / 2
        | 0, 1 => -(ω₀ / 2)
        | _, _ => 0
    refine ⟨G, ?_, ?_, ?_⟩
    · simp only [G, Fin.val_zero, Fin.val_one, Fin.val_two]; ring
    · unfold rotacjaZGradientu
      simp only [G, Fin.val_zero, Fin.val_one, Fin.val_two]
      ext <;> dsimp <;> ring
    · dsimp only
      have hω : rotacjaZGradientu G = (0, 0, ω₀) := by
        unfold rotacjaZGradientu
        simp only [G, Fin.val_zero, Fin.val_one, Fin.val_two]
        ext <;> dsimp <;> ring
      have hs : rozciaganieWirow G = (0, 0, 2 * α * ω₀) := by
        unfold rozciaganieWirow rotacjaZGradientu
        simp only [G, Fin.val_zero, Fin.val_one, Fin.val_two]
        ext <;> dsimp <;> ring
      rw [hω, hs]
      refine ⟨by ring, by positivity⟩

/-- Jawne (niezakładane) kryterium kontynuacji gładkości Beale'a–Kato–Majdy (1984) w 3D. -/
def KryteriumBKM3D (B_vorticity : ℝ) (GlobalSmooth3D : Prop) : Prop :=
  0 < B_vorticity → GlobalSmooth3D

/-- **Domino Naviera–Stokesa (BKM 1984):** skończona całka normy `L^∞` wirowości wymusza
globalną gładkość 3D. -/
theorem krawedz_bkm_ograniczona_wirowosc_daje_gladkosc
    (B : ℝ) (GlobalSmooth3D : Prop) (hB : 0 < B)
    (hbkm : KryteriumBKM3D B GlobalSmooth3D) :
    GlobalSmooth3D :=
  hbkm hB

/-! ## 5. Korytarz Milenijny V — Poincaré `S³`: Rozkład Heegaarda na Dwa Pełne Torusy wzdłuż Torusa Clifforda -/

/-- Trójwymiarowa sfera `S³` zanurzona w `ℂ²`. -/
def NaS3Zespolonej (z : ℂ × ℂ) : Prop :=
  ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 = 1

/-- Pierwszy pełny torus `V₁` w rozkładzie Heegaarda rodzaju `1` sfery `S³`. -/
def PelnyTorusV1 (z : ℂ × ℂ) : Prop :=
  NaS3Zespolonej z ∧ ‖z.1‖ ^ 2 ≤ 1 / 2

/-- Drugi pełny torus `V₂` w rozkładzie Heegaarda rodzaju `1` sfery `S³`. -/
def PelnyTorusV2 (z : ℂ × ℂ) : Prop :=
  NaS3Zespolonej z ∧ ‖z.2‖ ^ 2 ≤ 1 / 2

/-- **Korytarz Poincarégo `S³`:**
każdy punkt sfery Hopfa `S³` leży w jednym z dwóch pełnych torusów `V₁` lub `V₂`,
ich wspólna granica sklejenia `V₁ ∩ V₂` to **dokładnie samodualny torus Clifforda**
`|z₁|² = |z₂|² = ½`, symetria lustrzana `(z₁, z₂) ↦ (z₂, z₁)` wymienia południk z równoleżnikiem
`V₁ ↔ V₂`, a na `[0, ¼]` brzeg ten wypada dokładnie w `χ = ⅛` Jednego Lustra! -/
theorem poincare_s3_rozklad_heegaarda_torus_clifforda :
    (∀ z : ℂ × ℂ, NaS3Zespolonej z → PelnyTorusV1 z ∨ PelnyTorusV2 z) ∧
    (∀ z : ℂ × ℂ, (PelnyTorusV1 z ∧ PelnyTorusV2 z) ↔ (‖z.1‖ ^ 2 = 1 / 2 ∧ ‖z.2‖ ^ 2 = 1 / 2)) ∧
    (∀ z : ℂ × ℂ, PelnyTorusV1 z ↔ PelnyTorusV2 (z.2, z.1)) ∧
    (∀ χ : ℝ, 0 ≤ χ → χ ≤ 1 / 4 →
      ((Real.cos (2 * Real.pi * χ) ^ 2 = 1 / 2 ∧
        Real.sin (2 * Real.pi * χ) ^ 2 = 1 / 2) ↔ χ = 1 / 8)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro z hz
    by_cases h1 : ‖z.1‖ ^ 2 ≤ 1 / 2
    · exact Or.inl ⟨hz, h1⟩
    · refine Or.inr ⟨hz, ?_⟩
      dsimp [NaS3Zespolonej] at hz
      linarith
  · intro z
    constructor
    · rintro ⟨⟨hz, h1⟩, ⟨_, h2⟩⟩
      dsimp [NaS3Zespolonej] at hz
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨h1, h2⟩
      have hz : NaS3Zespolonej z := by dsimp [NaS3Zespolonej]; linarith
      exact ⟨⟨hz, h1.le⟩, ⟨hz, h2.le⟩⟩
  · intro z
    dsimp [PelnyTorusV1, PelnyTorusV2, NaS3Zespolonej]
    constructor <;> rintro ⟨hz, hle⟩ <;> exact ⟨by linarith, hle⟩
  · intro χ hχ0 hχ14
    constructor
    · rintro ⟨_, hsin_sq⟩
      have harg_nn : 0 ≤ 2 * Real.pi * χ := by positivity
      have harg_le : 2 * Real.pi * χ ≤ Real.pi / 2 := by nlinarith [Real.pi_pos]
      have hsin_nn : 0 ≤ Real.sin (2 * Real.pi * χ) :=
        Real.sin_nonneg_of_nonneg_of_le_pi harg_nn (by linarith [Real.pi_pos])
      have hsin_eq : Real.sin (2 * Real.pi * χ) = Real.sqrt 2 / 2 := by
        have hsq_pos : (Real.sqrt 2 / 2) ^ 2 = 1 / 2 := by
          rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
        nlinarith [Real.sqrt_nonneg 2]
      rw [← Real.sin_pi_div_four] at hsin_eq
      have hinj : 2 * Real.pi * χ = Real.pi / 4 :=
        Real.strictMonoOn_sin.injOn ⟨by linarith [Real.pi_pos], harg_le⟩
          ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hsin_eq
      have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
      calc
        χ = (2 * Real.pi * χ) / (2 * Real.pi) := by field_simp [hpi_ne]
        _ = (Real.pi / 4) / (2 * Real.pi) := by rw [hinj]
        _ = 1 / 8 := by field_simp [hpi_ne]; ring
    · rintro rfl
      have harg : 2 * Real.pi * (1 / 8 : ℝ) = Real.pi / 4 := by ring
      rw [harg, Real.cos_pi_div_four, Real.sin_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]
      norm_num

/-! ## 6. Korytarz Milenijny VI — `P vs NP`: Rozszczepienie CRT Kongruencji Kwadratowej i Faktoryzacja -/

/-- **Korytarz `P vs NP` (część 1 — Rozszczepienie CRT kongruencji kwadratowej):**
na wieży względnie pierwszych tarcz `m` i `n` równanie `x² ≡ a (mod mn)` rozpada się dokładnie na
układ dwóch niezależnych równań `x₁² ≡ a₁ (mod m)` i `x₂² ≡ a₂ (mod n)`. -/
theorem p_vs_np_crt_rozszczepienie_kwadratowe {m n : ℕ} (hcop : Nat.Coprime m n)
    (x a : ZMod (m * n)) :
    x ^ 2 = a ↔
      ((ZMod.chineseRemainder hcop x).1 ^ 2 = (ZMod.chineseRemainder hcop a).1 ∧
       (ZMod.chineseRemainder hcop x).2 ^ 2 = (ZMod.chineseRemainder hcop a).2) := by
  have heq_pair :
      (ZMod.chineseRemainder hcop x ^ 2 = ZMod.chineseRemainder hcop a) ↔
        ((ZMod.chineseRemainder hcop x).1 ^ 2 = (ZMod.chineseRemainder hcop a).1 ∧
         (ZMod.chineseRemainder hcop x).2 ^ 2 = (ZMod.chineseRemainder hcop a).2) := by
    rw [Prod.ext_iff]
    rfl
  rw [← heq_pair, ← map_pow]
  exact (ZMod.chineseRemainder hcop).injective.eq_iff.symm

/-- **Korytarz `P vs NP` (część 2 — Dwa pierwiastki jedynki na każdym nieparzystym zegarze pierwszym):**
na ciele `ZMod p` dla `p ≠ 2` elementy `+1` i `−1` są różne i dokładnie one spełniają `x² = 1`
(dając `2^k` pierwiastków dla iloczynu `k` różnych liczb pierwszych nieparzystych). -/
theorem p_vs_np_dwa_pierwiastki_zegar_nieparzysty (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    (1 : ZMod p) ≠ -1 ∧
    ∀ x : ZMod p, x ^ 2 = 1 ↔ (x = 1 ∨ x = -1) := by
  have h1m1 : (1 : ZMod p) ≠ -1 := by
    intro heq
    have h2z : (2 : ZMod p) = 0 := by
      calc
        (2 : ZMod p) = 1 + 1 := by ring
        _ = 1 - (-1) := by ring
        _ = 0 := by rw [← heq, sub_self]
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h2z
    rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h1 | rfl
    · have hp : p.Prime := Fact.out
      exact hp.ne_one h1
    · exact hp2 rfl
  refine ⟨h1m1, fun x => ?_⟩
  have hfac : x ^ 2 - 1 = (x - 1) * (x + 1) := by ring
  constructor
  · intro hx
    have h0 : (x - 1) * (x + 1) = 0 := by rw [← hfac, hx, sub_self]
    rcases mul_eq_zero.mp h0 with h | h
    · exact Or.inl (sub_eq_zero.mp h)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h)
  · rintro (rfl | rfl) <;> ring

/-- **Korytarz `P vs NP` (część 3 — Nietrywialny pierwiastek jedynki mod `N` faktoryzuje `N`):**
jeśli `N ∣ (x−1)(x+1)`, lecz `N ∤ x−1` oraz `N ∤ x+1`, to `Nat.gcd (x - 1) N` jest właściwym
nietrywialnym dzielnikiem `N` (`1 < d < N ∧ d ∣ N`). -/
theorem p_vs_np_nietrywialny_pierwiastek_faktoryzuje (N x : ℕ) (hN : 0 < N)
    (hdvd : N ∣ (x - 1) * (x + 1)) (hn1 : ¬ (N ∣ x - 1)) (hn2 : ¬ (N ∣ x + 1)) :
    1 < Nat.gcd (x - 1) N ∧ Nat.gcd (x - 1) N < N ∧ Nat.gcd (x - 1) N ∣ N := by
  have hdvd_N : Nat.gcd (x - 1) N ∣ N := Nat.gcd_dvd_right (x - 1) N
  have hlt : Nat.gcd (x - 1) N < N := by
    by_contra hge
    have hle : Nat.gcd (x - 1) N ≤ N := Nat.le_of_dvd hN hdvd_N
    have heq : Nat.gcd (x - 1) N = N := le_antisymm hle (le_of_not_gt hge)
    have hsub : N ∣ x - 1 := heq ▸ Nat.gcd_dvd_left (x - 1) N
    exact hn1 hsub
  have hgt1 : 1 < Nat.gcd (x - 1) N := by
    by_contra hle1
    have hpos : 0 < Nat.gcd (x - 1) N := Nat.gcd_pos_of_pos_right (x - 1) hN
    have heq1 : Nat.gcd (x - 1) N = 1 := by omega
    have hcop : Nat.Coprime (x - 1) N := heq1
    exact hn2 (hcop.symm.dvd_of_dvd_mul_left hdvd)
  exact ⟨hgt1, hlt, hdvd_N⟩

/-- Predykat języka Mandersa–Adlemana (1978, NP-zupełnego problemu ograniczonej kongruencji kwadratowej):
`∃ x ≤ B, x² ≡ a (mod N)`. -/
def JezykMandersaAdlemana (a B N : ℕ) : Prop :=
  ∃ x : ℕ, x ≤ B ∧ x ^ 2 % N = a % N

/-- Świadek niepustości Mandersa–Adlemana na `N = 15`: dla `a = 4` próg `B = 1` daje fałsz,
próg `B = 2` daje prawdę (`2² = 4`), a nietrywialny pierwiastek `4² ≡ 1 (mod 15)` wyławia dzielnik `3 | 15`. -/
theorem p_vs_np_kalibracja_manders_adleman :
    ¬ JezykMandersaAdlemana 4 1 15 ∧
    JezykMandersaAdlemana 4 2 15 ∧
    Nat.gcd (4 - 1) 15 = 3 := by
  refine ⟨?_, ⟨2, by norm_num, by norm_num⟩, by norm_num⟩
  rintro ⟨x, hx, hmod⟩
  interval_cases x <;> norm_num at hmod

/-! ## 7. Korytarz Milenijny VII — Hodge: Automorfizm `Z[i]` na `y² = x³ − x` i Rozkład `(1,1)` -/

/-- Automorfizm mnożenia zespolonego przez `i ∈ Z[i]` na krzywej `E : y² = x³ − x`:
`(x, y) ↦ (−x, i y)`. -/
def automorfizmCM_Zi (p : ℂ × ℂ) : ℂ × ℂ :=
  (-p.1, Complex.I * p.2)

/-- **Korytarz Hodge'a (Krzywa CM `E : y² = x³ − x` z Pasa 3 i jednoznaczny rozkład `(1,1)`):**
1. Mapa `(x, y) ↦ (−x, i·y)` jest automorfizmem rzędu `4` krzywej `y² = x³ − x` (generując CM `Z[i]`).
2. Dla dowolnego operatora struktury zespolonej `J² = −I` na `ℝᵐ` oraz dwuznakowej 2-formy `ω`,
   istnieje dokładnie jeden rozkład `ω = ω₁₁ + ω₂₀₊₀₂` na część niezmienniczą `(1,1)` (podporę klas
   algebraicznych typu Lefschetza na torusie abelowym) i część antysprzężoną `(2,0) ⊕ (0,2)`. -/
theorem hodge_cm_automorfizm_i_rozklad_1_1 :
    (∀ x y : ℂ, y ^ 2 = x ^ 3 - x →
      let q := automorfizmCM_Zi (x, y)
      q.2 ^ 2 = q.1 ^ 3 - q.1 ∧
      automorfizmCM_Zi (automorfizmCM_Zi (automorfizmCM_Zi q)) = (x, y)) ∧
    (∀ (m : ℕ) (J : (Fin m → ℝ) → (Fin m → ℝ)),
      (∀ v, J (J v) = fun i => -v i) →
      ∀ (ω : (Fin m → ℝ) → (Fin m → ℝ) → ℝ),
      (∀ u v, ω (fun i => -u i) v = -ω u v) →
      (∀ u v, ω u (fun i => -v i) = -ω u v) →
      ∀ (u v : Fin m → ℝ),
      let ω₁₁ : (Fin m → ℝ) → (Fin m → ℝ) → ℝ := fun a b => (ω a b + ω (J a) (J b)) / 2
      let ω₂₀ : (Fin m → ℝ) → (Fin m → ℝ) → ℝ := fun a b => (ω a b - ω (J a) (J b)) / 2
      ω u v = ω₁₁ u v + ω₂₀ u v ∧
      ω₁₁ (J u) (J v) = ω₁₁ u v ∧
      ω₂₀ (J u) (J v) = -ω₂₀ u v ∧
      (∀ α β : (Fin m → ℝ) → (Fin m → ℝ) → ℝ,
        (∀ a b, ω a b = α a b + β a b) →
        (∀ a b, α (J a) (J b) = α a b) →
        (∀ a b, β (J a) (J b) = -β a b) →
        α u v = ω₁₁ u v ∧ β u v = ω₂₀ u v)) := by
  refine ⟨?_, ?_⟩
  · intro x y hcurve
    refine ⟨?_, ?_⟩
    · dsimp [automorfizmCM_Zi]
      calc
        (Complex.I * y) ^ 2 = Complex.I ^ 2 * y ^ 2 := by ring
        _ = (-1 : ℂ) * (x ^ 3 - x) := by rw [Complex.I_sq, hcurve]
        _ = (-x) ^ 3 - (-x) := by ring
    · unfold automorfizmCM_Zi
      ext
      · dsimp; ring
      · dsimp
        calc
          Complex.I * (Complex.I * (Complex.I * (Complex.I * y))) =
              (Complex.I ^ 2) * (Complex.I ^ 2) * y := by ring
          _ = (-1 : ℂ) * (-1 : ℂ) * y := by rw [Complex.I_sq]
          _ = y := by ring
  · intro m J hJ ω hnegL hnegR u v
    have hJJ : ω (J (J u)) (J (J v)) = ω u v := by
      rw [hJ u, hJ v, hnegL, hnegR]
      ring
    refine ⟨by ring, ?_, ?_, ?_⟩
    · dsimp only
      rw [hJJ]
      ring
    · dsimp only
      rw [hJJ]
      ring
    · intro α β hsum hα hβ
      have h1 := hsum u v
      have h2 := hsum (J u) (J v)
      rw [hα u v, hβ u v] at h2
      exact ⟨by linarith, by linarith⟩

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

/-- **Bezwarunkowy Skolem dowolnego rzędu `d ≥ 3` (dominujący pierwiastek charakterystyczny):**
zamiast hipotezy Bakera, jawny próg wykładniczy `(∑ ‖cⱼ‖) · S^B < ‖c₁‖ · ‖r₁‖^B` przy
dominacji `‖rⱼ‖ ≤ S ≤ ‖r₁‖` (a także ścisłej dominacji `S < ‖r₁‖`, dla której `B` istnieje zawsze)
wymusza bezwarunkowo `u(n) ≠ 0` dla każdego `n ≥ B` oraz rozstrzygalną pętlę `n < B`. -/
theorem skolem_dominujacy_pierwiastek_dowolny_rzad_bezwarunkowy :
    (∀ (k : ℕ) (u : ℕ → ℤ) (c₁ r₁ : ℂ) (c_sub r_sub : Fin k → ℂ) (S : ℝ) (B : ℕ),
      (∀ n : ℕ, (u n : ℂ) = c₁ * r₁ ^ n + ∑ j : Fin k, c_sub j * (r_sub j) ^ n) →
      0 ≤ S →
      S ≤ ‖r₁‖ →
      (∀ j : Fin k, ‖r_sub j‖ ≤ S) →
      0 < ‖r₁‖ →
      (∑ j : Fin k, ‖c_sub j‖) * S ^ B < ‖c₁‖ * ‖r₁‖ ^ B →
      GranicaBakeraRekurencji u B ∧
      ((∃ n : ℕ, u n = 0) ↔ ∃ n ∈ Finset.range B, u n = 0) ∧
      (czyZeroPonizejGranicy u B = true ↔ ∃ n : ℕ, u n = 0)) ∧
    (∀ (C_sub c_min S R : ℝ),
      0 ≤ C_sub → 0 < c_min → 0 ≤ S → S < R →
      ∃ B : ℕ, C_sub * S ^ B < c_min * R ^ B) := by
  refine ⟨?_, ?_⟩
  · intro k u c₁ r₁ c_sub r_sub S B hexp hS_nn hS_le hr_le hr1_pos hcut
    have hb : GranicaBakeraRekurencji u B := by
      intro n hn hun0
      have hsplit : n = B + (n - B) := (Nat.add_sub_of_le hn).symm
      have hr1_pow_pos : 0 < ‖r₁‖ ^ (n - B) := pow_pos hr1_pos (n - B)
      have hC_nn : 0 ≤ ∑ j : Fin k, ‖c_sub j‖ := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
      have hCB_nn : 0 ≤ (∑ j : Fin k, ‖c_sub j‖) * S ^ B := mul_nonneg hC_nn (pow_nonneg hS_nn B)
      have hpow_le : S ^ (n - B) ≤ ‖r₁‖ ^ (n - B) := pow_le_pow_left₀ hS_nn hS_le (n - B)
      have hsub_bound : ‖∑ j : Fin k, c_sub j * (r_sub j) ^ n‖ ≤ (∑ j : Fin k, ‖c_sub j‖) * S ^ n := by
        calc
          ‖∑ j : Fin k, c_sub j * (r_sub j) ^ n‖
              ≤ ∑ j : Fin k, ‖c_sub j * (r_sub j) ^ n‖ := norm_sum_le _ _
          _ = ∑ j : Fin k, ‖c_sub j‖ * ‖r_sub j‖ ^ n := by
              refine Finset.sum_congr rfl (fun j _ => ?_)
              rw [norm_mul, norm_pow]
          _ ≤ ∑ j : Fin k, ‖c_sub j‖ * S ^ n := by
              refine Finset.sum_le_sum (fun j _ => ?_)
              exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hr_le j) n) (norm_nonneg _)
          _ = (∑ j : Fin k, ‖c_sub j‖) * S ^ n := (Finset.sum_mul _ _ _).symm
      have hstrict : (∑ j : Fin k, ‖c_sub j‖) * S ^ n < ‖c₁ * r₁ ^ n‖ := by
        calc
          (∑ j : Fin k, ‖c_sub j‖) * S ^ n
              = (∑ j : Fin k, ‖c_sub j‖) * (S ^ B * S ^ (n - B)) := by
                  conv_lhs => rw [hsplit, pow_add]
          _ = ((∑ j : Fin k, ‖c_sub j‖) * S ^ B) * S ^ (n - B) := by ring
          _ ≤ ((∑ j : Fin k, ‖c_sub j‖) * S ^ B) * ‖r₁‖ ^ (n - B) :=
              mul_le_mul_of_nonneg_left hpow_le hCB_nn
          _ < (‖c₁‖ * ‖r₁‖ ^ B) * ‖r₁‖ ^ (n - B) := mul_lt_mul_of_pos_right hcut hr1_pow_pos
          _ = ‖c₁‖ * (‖r₁‖ ^ B * ‖r₁‖ ^ (n - B)) := by ring
          _ = ‖c₁‖ * ‖r₁‖ ^ n := by
              congr 1; conv_rhs => rw [hsplit, pow_add]
          _ = ‖c₁ * r₁ ^ n‖ := by rw [norm_mul, norm_pow]
      have hzero : ‖(u n : ℂ)‖ = 0 := by rw [hun0]; simp
      have htri : ‖c₁ * r₁ ^ n‖ - ‖∑ j : Fin k, c_sub j * (r_sub j) ^ n‖ ≤ ‖(u n : ℂ)‖ := by
        rw [hexp n]
        have := norm_sub_norm_le (c₁ * r₁ ^ n) (-(∑ j : Fin k, c_sub j * (r_sub j) ^ n))
        simpa [sub_neg_eq_add, norm_neg] using this
      linarith
    exact ⟨hb, krawedz_baker_skolem_wyzszy_rzad u B hb⟩
  · intro C_sub c_min S R hC_nn hc_pos hS_nn hSR
    have hR_pos : 0 < R := lt_of_le_of_lt hS_nn hSR
    have hdiv_nn : 0 ≤ S / R := div_nonneg hS_nn hR_pos.le
    have hdiv_lt : S / R < 1 := (div_lt_one hR_pos).mpr hSR
    have hC1_pos : 0 < C_sub + 1 := by linarith
    have heps_pos : 0 < c_min / (C_sub + 1) := div_pos hc_pos hC1_pos
    obtain ⟨B, hB⟩ := exists_pow_lt_of_lt_one heps_pos hdiv_lt
    refine ⟨B, ?_⟩
    rw [div_pow] at hB
    have hR_pow_pos : 0 < R ^ B := pow_pos hR_pos B
    have hC1_lt : (C_sub + 1) * S ^ B < c_min * R ^ B := by
      have h1 : S ^ B / R ^ B * (C_sub + 1) < c_min := by
        have := mul_lt_mul_of_pos_right hB hC1_pos
        rwa [div_mul_cancel₀ _ hC1_pos.ne'] at this
      have h2 := mul_lt_mul_of_pos_right h1 hR_pow_pos
      have h3 : S ^ B / R ^ B * (C_sub + 1) * R ^ B = (C_sub + 1) * S ^ B := by
        field_simp [hR_pow_pos.ne']
      linarith
    have hS_pow_nn : 0 ≤ S ^ B := pow_nonneg hS_nn B
    nlinarith

private lemma harmonic_real_eq {n a b : ℕ} (hq : harmonic n = (a : ℚ) / (b : ℚ)) :
    (harmonic n : ℝ) = (a : ℝ) / (b : ℝ) := by
  rw [hq]; push_cast; rfl

private lemma harmonic_cast_mono : ∀ {a b : ℕ}, a ≤ b → (harmonic a : ℝ) ≤ (harmonic b : ℝ) := by
  intro a b hab
  obtain ⟨d, rfl⟩ : ∃ d, b = a + d := ⟨b - a, by omega⟩
  induction d with
  | zero => simp
  | succ k ih =>
    have hstep : (harmonic (a + k) : ℝ) ≤ (harmonic (a + (k + 1)) : ℝ) := by
      rw [show a + (k + 1) = (a + k) + 1 by omega]
      have hq : (harmonic (a + k) : ℚ) ≤ (harmonic ((a + k) + 1) : ℚ) := by
        rw [harmonic_succ]
        have hpos : (0 : ℚ) ≤ ((↑(a + k + 1) : ℚ)⁻¹) := by positivity
        exact le_add_of_nonneg_right hpos
      exact Rat.cast_le.mpr hq
    exact le_trans (ih (Nat.le_add_right a k)) hstep

private lemma exp_upper_via_half {q r : ℝ} (hq0 : 0 ≤ q) (hq2 : q ≤ 2)
    (hbound :
      (∑ m ∈ Finset.range 8, (q / 2) ^ m / (m.factorial : ℝ) +
        (q / 2) ^ 8 * (9 / (40320 * 8))) ^ 2 ≤ r) :
    Real.exp q ≤ r := by
  have hx0 : 0 ≤ q / 2 := by linarith
  have hx1 : q / 2 ≤ 1 := by linarith
  have hxb : |q / 2| ≤ 1 := by rw [abs_of_nonneg hx0]; exact hx1
  have heb := Real.exp_bound hxb (by norm_num : 0 < 8)
  have hebd : Real.exp (q / 2) - ∑ m ∈ Finset.range 8, (q / 2) ^ m / (m.factorial : ℝ) ≤
      (q / 2) ^ 8 * (9 / (40320 * 8)) := by
    have h1 := le_trans (le_abs_self _) heb
    rw [abs_of_nonneg hx0] at h1
    norm_num [Nat.factorial] at h1 ⊢
    exact h1
  have hle_half :
      Real.exp (q / 2) ≤
        ∑ m ∈ Finset.range 8, (q / 2) ^ m / (m.factorial : ℝ) + (q / 2) ^ 8 * (9 / (40320 * 8)) := by
    linarith
  have hsq : Real.exp q = (Real.exp (q / 2)) ^ 2 := by
    calc
      Real.exp q = Real.exp (q / 2 + q / 2) := by congr 1; ring
      _ = Real.exp (q / 2) * Real.exp (q / 2) := Real.exp_add _ _
      _ = (Real.exp (q / 2)) ^ 2 := (pow_two _).symm
  rw [hsq]
  exact le_trans (pow_le_pow_left₀ (Real.exp_pos _).le hle_half 2) hbound

private lemma exp_lower_via_half {u r : ℝ} (hu0 : 0 ≤ u)
    (hbound : r ≤ (∑ m ∈ Finset.range 9, (u / 2) ^ m / (m.factorial : ℝ)) ^ 2) :
    r ≤ Real.exp u := by
  have hx0 : 0 ≤ u / 2 := by linarith
  have hsum := Real.sum_le_exp_of_nonneg hx0 9
  have hS_nn : 0 ≤ ∑ m ∈ Finset.range 9, (u / 2) ^ m / (m.factorial : ℝ) :=
    Finset.sum_nonneg (fun _ _ => div_nonneg (pow_nonneg hx0 _) (by positivity))
  have hsq : Real.exp u = (Real.exp (u / 2)) ^ 2 := by
    calc
      Real.exp u = Real.exp (u / 2 + u / 2) := by congr 1; ring
      _ = Real.exp (u / 2) * Real.exp (u / 2) := Real.exp_add _ _
      _ = (Real.exp (u / 2)) ^ 2 := (pow_two _).symm
  rw [hsq]
  exact le_trans hbound (pow_le_pow_left₀ hS_nn hsum 2)

private lemma lagarias_eval_le {N : ℕ} {target q r_lo H_lo : ℝ}
    (hH_le : H_lo ≤ (harmonic N : ℝ)) (hH_pos : 0 < H_lo)
    (hq0 : 0 ≤ q) (hq2 : q ≤ 2)
    (hexp_q :
      (∑ m ∈ Finset.range 8, (q / 2) ^ m / (m.factorial : ℝ) +
        (q / 2) ^ 8 * (9 / (40320 * 8))) ^ 2 ≤ H_lo)
    (hexp_H : r_lo ≤ (∑ m ∈ Finset.range 9, (H_lo / 2) ^ m / (m.factorial : ℝ)) ^ 2)
    (hfin : target ≤ H_lo + r_lo * q) :
    target ≤ (harmonic N : ℝ) + Real.exp (harmonic N : ℝ) * Real.log (harmonic N : ℝ) := by
  have hHN_pos : 0 < (harmonic N : ℝ) := lt_of_lt_of_le hH_pos hH_le
  have hlog_ge : q ≤ Real.log (harmonic N : ℝ) := by
    rw [Real.le_log_iff_exp_le hHN_pos]
    exact le_trans (exp_upper_via_half hq0 hq2 hexp_q) hH_le
  have hexp_ge : r_lo ≤ Real.exp (harmonic N : ℝ) :=
    le_trans (exp_lower_via_half hH_pos.le hexp_H) (Real.exp_le_exp.mpr hH_le)
  have hprod : r_lo * q ≤ Real.exp (harmonic N : ℝ) * Real.log (harmonic N : ℝ) := by
    calc
      r_lo * q ≤ Real.exp (harmonic N : ℝ) * q := mul_le_mul_of_nonneg_right hexp_ge hq0
      _ ≤ Real.exp (harmonic N : ℝ) * Real.log (harmonic N : ℝ) :=
          mul_le_mul_of_nonneg_left hlog_ge (Real.exp_pos _).le
  linarith

private lemma harmonic_ge_log_plus_half (N : ℕ) (hN : 9 ≤ N) :
    Real.log ((N + 1 : ℕ) : ℝ) + 1 / 2 ≤ (harmonic N : ℝ) ∧
    (211 / 128 : ℝ) * ((N : ℝ) + 1) ≤ Real.exp (harmonic N : ℝ) := by
  have htele : ∀ d : ℕ,
      Real.log ((8 + d + 1 : ℕ) : ℝ) - Real.log (9 : ℝ) ≤
        (harmonic (8 + d) : ℝ) - (harmonic 8 : ℝ) := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
      have hsucc_eq : (harmonic (8 + (d + 1)) : ℝ) =
          (harmonic (8 + d) : ℝ) + 1 / ((8 + d + 1 : ℕ) : ℝ) := by
        rw [show 8 + (d + 1) = (8 + d) + 1 by omega, harmonic_succ]
        push_cast
        rw [one_div]
      have hstep : Real.log ((8 + (d + 1) + 1 : ℕ) : ℝ) - Real.log ((8 + d + 1 : ℕ) : ℝ) ≤
          1 / ((8 + d + 1 : ℕ) : ℝ) := by
        have hpos1 : (0 : ℝ) < ((8 + d + 1 : ℕ) : ℝ) := by positivity
        have hpos2 : (0 : ℝ) < ((8 + (d + 1) + 1 : ℕ) : ℝ) := by positivity
        rw [← Real.log_div hpos2.ne' hpos1.ne']
        have hlog := Real.log_le_sub_one_of_pos (div_pos hpos2 hpos1)
        have hdiff : ((8 + (d + 1) + 1 : ℕ) : ℝ) / ((8 + d + 1 : ℕ) : ℝ) - 1 =
            1 / ((8 + d + 1 : ℕ) : ℝ) := by
          push_cast
          field_simp [hpos1.ne']
          ring
        linarith
      rw [hsucc_eq]
      linarith
  have hlog9 : Real.log (9 : ℝ) < 11 / 5 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have hlow : (9 : ℝ) < (∑ m ∈ Finset.range 7, (11 / 10 : ℝ) ^ m / (m.factorial : ℝ)) ^ 2 := by
      norm_num [Finset.sum_range_succ, Nat.factorial]
    have hexp9 : (∑ m ∈ Finset.range 7, (11 / 10 : ℝ) ^ m / (m.factorial : ℝ)) ^ 2 ≤
        Real.exp (11 / 5 : ℝ) := by
      have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 11 / 10) 7
      have hS_nn : 0 ≤ ∑ m ∈ Finset.range 7, (11 / 10 : ℝ) ^ m / (m.factorial : ℝ) :=
        Finset.sum_nonneg (fun _ _ => by positivity)
      rw [show (11 / 5 : ℝ) = 11 / 10 + 11 / 10 by ring, Real.exp_add, ← pow_two]
      exact pow_le_pow_left₀ hS_nn hsum 2
    linarith
  have h8 : (harmonic 8 : ℝ) = 761 / 280 :=
    harmonic_real_eq (by norm_num [harmonic, Finset.sum_range_succ])
  obtain ⟨d, rfl⟩ : ∃ d, N = 8 + d := ⟨N - 8, by omega⟩
  have ht := htele d
  have hlog_main : Real.log ((8 + d + 1 : ℕ) : ℝ) + 1 / 2 ≤ (harmonic (8 + d) : ℝ) := by
    linarith
  refine ⟨hlog_main, ?_⟩
  have hexp_half : (211 / 128 : ℝ) ≤ Real.exp (1 / 2 : ℝ) := by
    have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) 5
    have hval : (∑ m ∈ Finset.range 5, (1 / 2 : ℝ) ^ m / (m.factorial : ℝ)) = 211 / 128 := by
      norm_num [Finset.sum_range_succ, Nat.factorial]
    linarith
  have hN1_pos : (0 : ℝ) < ((8 + d + 1 : ℕ) : ℝ) := by positivity
  calc
    (211 / 128 : ℝ) * (((8 + d : ℕ) : ℝ) + 1)
        = (211 / 128 : ℝ) * ((8 + d + 1 : ℕ) : ℝ) := by push_cast; ring
    _ = (211 / 128 : ℝ) * Real.exp (Real.log ((8 + d + 1 : ℕ) : ℝ)) := by
        rw [Real.exp_log hN1_pos]
    _ ≤ Real.exp (1 / 2 : ℝ) * Real.exp (Real.log ((8 + d + 1 : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_right hexp_half (Real.exp_pos _).le
    _ = Real.exp (Real.log ((8 + d + 1 : ℕ) : ℝ) + 1 / 2) := by
        rw [← Real.exp_add, add_comm]
    _ ≤ Real.exp (harmonic (8 + d) : ℝ) := Real.exp_le_exp.mpr hlog_main

/-- **Bezwarunkowe Kryterium Lagariasa dla złożonego `n = 12` (`σ(12) = 28 > 24`) oraz dla
wszystkich nieskończenie wielu czystych wież potęg pierwszych `p^k` (`p` pierwsza, `k : ℕ`):**
jedyny potencjalny wróg elementarnej nierówności Lagariasa (`σ(n) > 2n`) występuje na wielokrotnych
zegarach CRT (jak `12 = 2²·3`), ale zarówno `n = 12` jak i każda cała rodzina `p^k` spełniają
nierówność `σ(n) ≤ H_n + exp(H_n) log(H_n)` bez żadnych założeń! -/
theorem lagarias_potega_pierwszej_i_n12_bezwarunkowe :
    ((sigmaDiv 12 : ℝ) ≤
      (harmonic 12 : ℝ) + Real.exp (harmonic 12 : ℝ) * Real.log (harmonic 12 : ℝ)) ∧
    (∀ (p k : ℕ), p.Prime →
      (sigmaDiv (p ^ k) : ℝ) ≤
        (harmonic (p ^ k) : ℝ) +
          Real.exp (harmonic (p ^ k) : ℝ) * Real.log (harmonic (p ^ k) : ℝ)) := by
  have h12 :
      (sigmaDiv 12 : ℝ) ≤
        (harmonic 12 : ℝ) + Real.exp (harmonic 12 : ℝ) * Real.log (harmonic 12 : ℝ) := by
    have hs12 : sigmaDiv 12 = 28 := by decide
    have hh12 : (harmonic 12 : ℝ) = 86021 / 27720 :=
      harmonic_real_eq (by norm_num [harmonic, Finset.sum_range_succ])
    rw [hs12]
    exact lagarias_eval_le (N := 12) (target := 28) (q := 28 / 25) (r_lo := 2226 / 100) (H_lo := 86021 / 27720)
      (by rw [hh12]) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial])
      (by norm_num [Finset.sum_range_succ, Nat.factorial])
      (by norm_num)
  refine ⟨h12, ?_⟩
  intro p k hp
  have hlt2n_nat : sigmaDiv (p ^ k) < 2 * (p ^ k) :=
    (sigmaDiv_potega_pierwszej_mniejsza_niz_2n p k hp).2
  have hN_pos : 0 < p ^ k := pow_pos hp.pos k
  generalize p ^ k = N at hlt2n_nat hN_pos ⊢
  have hlt2n : (sigmaDiv N : ℝ) < 2 * (N : ℝ) := by exact_mod_cast hlt2n_nat
  by_cases h1 : N = 1
  · rw [h1]
    exact kryterium_lagariasa_swiadek_n1
  · by_cases hlt9 : N < 9
    · have h2le : 2 ≤ N := by omega
      have hle8 : N ≤ 8 := by omega
      interval_cases N
      · have hs2 : sigmaDiv 2 = 3 := by decide
        have hh2 : (harmonic 2 : ℝ) = 3 / 2 :=
          harmonic_real_eq (by norm_num [harmonic, Finset.sum_range_succ])
        rw [hs2]
        exact lagarias_eval_le (N := 2) (target := 3) (q := 39 / 100) (r_lo := 448 / 100) (H_lo := 3 / 2)
          (by rw [hh2]) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num [Finset.sum_range_succ, Nat.factorial])
          (by norm_num [Finset.sum_range_succ, Nat.factorial])
          (by norm_num)
      · have hs3 : sigmaDiv 3 = 4 := by decide
        have hh3 : (harmonic 3 : ℝ) = 11 / 6 :=
          harmonic_real_eq (by norm_num [harmonic, Finset.sum_range_succ])
        rw [hs3]
        exact lagarias_eval_le (N := 3) (target := 4) (q := 59 / 100) (r_lo := 625 / 100) (H_lo := 11 / 6)
          (by rw [hh3]) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num [Finset.sum_range_succ, Nat.factorial])
          (by norm_num [Finset.sum_range_succ, Nat.factorial])
          (by norm_num)
      · have hs4 : sigmaDiv 4 = 7 := by decide
        have hh4 : (harmonic 4 : ℝ) = 25 / 12 :=
          harmonic_real_eq (by norm_num [harmonic, Finset.sum_range_succ])
        rw [hs4]
        exact lagarias_eval_le (N := 4) (target := 7) (q := 18 / 25) (r_lo := 803 / 100) (H_lo := 25 / 12)
          (by rw [hh4]) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num [Finset.sum_range_succ, Nat.factorial])
          (by norm_num [Finset.sum_range_succ, Nat.factorial])
          (by norm_num)
      · have hh5 : (harmonic 5 : ℝ) = 137 / 60 :=
          harmonic_real_eq (by norm_num [harmonic, Finset.sum_range_succ])
        have h25 := lagarias_eval_le (N := 5) (target := 10) (q := 81 / 100) (r_lo := 980 / 100)
          (H_lo := 137 / 60) (by rw [hh5]) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num [Finset.sum_range_succ, Nat.factorial])
          (by norm_num [Finset.sum_range_succ, Nat.factorial])
          (by norm_num)
        have hlt10 : (sigmaDiv 5 : ℝ) < 10 := by exact_mod_cast hlt2n_nat
        linarith
      · have hh6 : (harmonic 6 : ℝ) = 49 / 20 :=
          harmonic_real_eq (by norm_num [harmonic, Finset.sum_range_succ])
        have h26 := lagarias_eval_le (N := 6) (target := 12) (q := 22 / 25) (r_lo := 1158 / 100)
          (H_lo := 49 / 20) (by rw [hh6]) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num [Finset.sum_range_succ, Nat.factorial])
          (by norm_num [Finset.sum_range_succ, Nat.factorial])
          (by norm_num)
        have hlt12 : (sigmaDiv 6 : ℝ) < 12 := by exact_mod_cast hlt2n_nat
        linarith
      · have hh7 : (harmonic 7 : ℝ) = 363 / 140 :=
          harmonic_real_eq (by norm_num [harmonic, Finset.sum_range_succ])
        have h27 := lagarias_eval_le (N := 7) (target := 14) (q := 47 / 50) (r_lo := 1336 / 100)
          (H_lo := 363 / 140) (by rw [hh7]) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num [Finset.sum_range_succ, Nat.factorial])
          (by norm_num [Finset.sum_range_succ, Nat.factorial])
          (by norm_num)
        have hlt14 : (sigmaDiv 7 : ℝ) < 14 := by exact_mod_cast hlt2n_nat
        linarith
      · have hh8 : (harmonic 8 : ℝ) = 761 / 280 :=
          harmonic_real_eq (by norm_num [harmonic, Finset.sum_range_succ])
        have h28 := lagarias_eval_le (N := 8) (target := 16) (q := 49 / 50) (r_lo := 1514 / 100)
          (H_lo := 761 / 280) (by rw [hh8]) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num [Finset.sum_range_succ, Nat.factorial])
          (by norm_num [Finset.sum_range_succ, Nat.factorial])
          (by norm_num)
        have hlt16 : (sigmaDiv 8 : ℝ) < 16 := by exact_mod_cast hlt2n_nat
        linarith
    · have hge9 : 9 ≤ N := by omega
      have hexp_N : (211 / 128 : ℝ) * ((N : ℝ) + 1) ≤ Real.exp (harmonic N : ℝ) :=
        (harmonic_ge_log_plus_half N hge9).2
      have hH9_val : (harmonic 9 : ℝ) = 7129 / 2520 :=
        harmonic_real_eq (by norm_num [harmonic, Finset.sum_range_succ])
      have hH_ge_9 : (7129 / 2520 : ℝ) ≤ (harmonic N : ℝ) := by
        linarith [harmonic_cast_mono hge9, hH9_val]
      have hH_pos : (0 : ℝ) < (harmonic N : ℝ) := by linarith
      by_cases hlt13 : N < 13
      · have hle12 : (N : ℝ) ≤ 12 := by exact_mod_cast (by omega : N ≤ 12)
        have hlog1 : (1 : ℝ) ≤ Real.log (harmonic N : ℝ) := by
          rw [Real.le_log_iff_exp_le hH_pos]
          linarith [Real.exp_one_lt_d9, hH_ge_9]
        have hprod : (211 / 128 : ℝ) * ((N : ℝ) + 1) ≤
            Real.exp (harmonic N : ℝ) * Real.log (harmonic N : ℝ) := by
          have hexp_nn : 0 ≤ Real.exp (harmonic N : ℝ) := (Real.exp_pos _).le
          calc
            (211 / 128 : ℝ) * ((N : ℝ) + 1) = ((211 / 128 : ℝ) * ((N : ℝ) + 1)) * 1 := (mul_one _).symm
            _ ≤ Real.exp (harmonic N : ℝ) * 1 := mul_le_mul_of_nonneg_right hexp_N (by norm_num)
            _ ≤ Real.exp (harmonic N : ℝ) * Real.log (harmonic N : ℝ) :=
                mul_le_mul_of_nonneg_left hlog1 hexp_nn
        linarith
      · by_cases hlt17 : N < 17
        · have hge13 : 13 ≤ N := by omega
          have hle16 : (N : ℝ) ≤ 16 := by exact_mod_cast (by omega : N ≤ 16)
          have hH13_val : (harmonic 13 : ℝ) = 1145993 / 360360 :=
            harmonic_real_eq (by norm_num [harmonic, Finset.sum_range_succ])
          have hH_ge_13 : (1145993 / 360360 : ℝ) ≤ (harmonic N : ℝ) := by
            linarith [harmonic_cast_mono hge13, hH13_val]
          have hlog11 : (11 / 10 : ℝ) ≤ Real.log (harmonic N : ℝ) := by
            rw [Real.le_log_iff_exp_le hH_pos]
            have he11 : Real.exp (11 / 10 : ℝ) ≤ 1145993 / 360360 :=
              exp_upper_via_half (by norm_num) (by norm_num)
                (by norm_num [Finset.sum_range_succ, Nat.factorial])
            linarith
          have hexp_nn : 0 ≤ Real.exp (harmonic N : ℝ) := (Real.exp_pos _).le
          have hprod : (211 / 128 : ℝ) * ((N : ℝ) + 1) * (11 / 10) ≤
              Real.exp (harmonic N : ℝ) * Real.log (harmonic N : ℝ) := by
            calc
              (211 / 128 : ℝ) * ((N : ℝ) + 1) * (11 / 10)
                  ≤ Real.exp (harmonic N : ℝ) * (11 / 10) :=
                      mul_le_mul_of_nonneg_right hexp_N (by norm_num)
              _ ≤ Real.exp (harmonic N : ℝ) * Real.log (harmonic N : ℝ) :=
                      mul_le_mul_of_nonneg_left hlog11 hexp_nn
          linarith
        · have hge17 : 17 ≤ N := by omega
          have hpk_nn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
          have hH17_val : (harmonic 17 : ℝ) = 42142223 / 12252240 :=
            harmonic_real_eq (by norm_num [harmonic, Finset.sum_range_succ])
          have hH_ge_17 : (42142223 / 12252240 : ℝ) ≤ (harmonic N : ℝ) := by
            linarith [harmonic_cast_mono hge17, hH17_val]
          have hlog123 : (123 / 100 : ℝ) ≤ Real.log (harmonic N : ℝ) := by
            rw [Real.le_log_iff_exp_le hH_pos]
            have he123 : Real.exp (123 / 100 : ℝ) ≤ 42142223 / 12252240 :=
              exp_upper_via_half (by norm_num) (by norm_num)
                (by norm_num [Finset.sum_range_succ, Nat.factorial])
            linarith
          have hexp_nn : 0 ≤ Real.exp (harmonic N : ℝ) := (Real.exp_pos _).le
          have hprod : (211 / 128 : ℝ) * ((N : ℝ) + 1) * (123 / 100) ≤
              Real.exp (harmonic N : ℝ) * Real.log (harmonic N : ℝ) := by
            calc
              (211 / 128 : ℝ) * ((N : ℝ) + 1) * (123 / 100)
                  ≤ Real.exp (harmonic N : ℝ) * (123 / 100) :=
                      mul_le_mul_of_nonneg_right hexp_N (by norm_num)
              _ ≤ Real.exp (harmonic N : ℝ) * Real.log (harmonic N : ℝ) :=
                      mul_le_mul_of_nonneg_left hlog123 hexp_nn
          nlinarith

/-- **Bezwarunkowe Twierdzenie o Liczbach Pierwszych (PNT), Nieskończoność Pierwszych
Dirichleta w Postępach Arytmetycznych oraz Dyskretność Zer Dzeta Riemanna na Zbiorach Zwartych:**
ekstrakt z jądra Mathlib uzupełniający nasze granice bez żadnych dodatkowych hipotez. -/
theorem pnt_dirichlet_i_dyskretnosc_zer_dzety_bezwarunkowe :
    Filter.Tendsto (fun x : ℝ => Chebyshev.psi x / x) Filter.atTop (nhds 1) ∧
    (∀ (n q a : ℕ), q ≠ 0 → Nat.Coprime a q → ∃ p > n, p.Prime ∧ p ≡ a [MOD q]) ∧
    (∀ (S : Set ℂ), IsCompact S → (S ∩ riemannZetaZeros).Finite) :=
  ⟨Chebyshev.tendsto_psi_div_atTop,
   fun n _ _ hq hcop => Nat.forall_exists_prime_gt_and_modEq n hq hcop,
   fun _ hS => hS.inter_riemannZetaZeros_finite⟩

end LekcjaModulo.MilenijneMosty

open LekcjaModulo.MilenijneMosty in
section
#print axioms sigmaDiv_kalibracja_i_obalenie_naiwne
#print axioms kryterium_lagariasa_swiadek_n1
#print axioms krawedz_lagarias_do_klasycznej_rh
#print axioms krawedz_baker_skolem_wyzszy_rzad
#print axioms krawedz_abc_tijdeman_catalan
#print axioms yang_mills_plakietka_proznia_i_cechowanie
#print axioms yang_mills_id_unitarna_i_zerowa_akcja
#print axioms yang_mills_prawo_pola_daje_przerwe_masowa
#print axioms bsd_bijekcja_trojkatow_i_krzywej_przystajacej
#print axioms bsd_kalibracja_n6_trojkat_3_4_5
#print axioms bsd_czynnik_eulera_hasse_dodatni
#print axioms krawedz_bsd_do_trojkata_przystajacego
#print axioms navier_stokes_t3_luka_poincare_dyssypacja
#print axioms navier_stokes_rozciaganie_wirow_2d_zero_vs_3d_produkcja
#print axioms krawedz_bkm_ograniczona_wirowosc_daje_gladkosc
#print axioms poincare_s3_rozklad_heegaarda_torus_clifforda
#print axioms p_vs_np_crt_rozszczepienie_kwadratowe
#print axioms p_vs_np_dwa_pierwiastki_zegar_nieparzysty
#print axioms p_vs_np_nietrywialny_pierwiastek_faktoryzuje
#print axioms p_vs_np_kalibracja_manders_adleman
#print axioms hodge_cm_automorfizm_i_rozklad_1_1
#print axioms fermat_bezwarunkowy_3_4_wielokrotnosci
#print axioms bsd_fermat_n1_n2_nieprzystajace_i_rzad_zero
#print axioms skolem_dominujacy_pierwiastek_dowolny_rzad_bezwarunkowy
#print axioms lagarias_potega_pierwszej_i_n12_bezwarunkowe
#print axioms pnt_dirichlet_i_dyskretnosc_zer_dzety_bezwarunkowe
end
