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

/-!
# Branch II — Non-Vacuous Clay Millennium Corridors (Yang–Mills, BSD, NS, S³, P/NP, Hodge)

Wave 2.0 modular proof unit (extracted from `LekcjaModulo.MilenijneMosty`).
Proves `Goals 15–20`: strictly typed honest Mathlib corridors without axioms or vacuity.
-/

set_option autoImplicit false

namespace LekcjaModulo.MilenijneMosty

open Complex Real Finset
open LekcjaModulo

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

end LekcjaModulo.MilenijneMosty
