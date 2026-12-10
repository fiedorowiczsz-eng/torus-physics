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
import TorusPhysics.Branch2_CarryCollision.DirichletStripAndWeilLi
import TorusPhysics.Branch2_CarryCollision.WronskianAndPrimitiveGRH

/-!
# Branch II — Mumford–Noether Cancellation, SL₂(ℂ) Hadamard Infimum & Linear-Log abc/GRH Attack

Wave 2.0 modular proof unit (extracted from `LekcjaModulo.LabAbcGRH`).
Proves `Goal_26` (`SL₂(ℂ)` wedge infimum, 3-way `Δ_add` defect, `c < 2 rad(abc)`, Euler `Re > 0` & Hadamard kernel).
-/

set_option autoImplicit false

namespace LekcjaModulo.LabAbcGRH

open scoped BigOperators
open Complex Finset

/-! ## Wave 1.9: Most Mumforda–Noethera, Wariacyjny Klin `SL₂(ℂ)` i Atak na `abc` oraz `GRH` -/

/-- **Algebraiczne kasowanie osobliwych węzłów Mumforda–Noethera i zamknięcie grupowe `SL_n`:**
ze wzorów Mumforda (`λ₂ = 13 λ₁ - δ`) i Noethera (`12 λ₁ = ω² + δ`) osobliwy składnik węzłów `δ`
kasuje się tożsamościowo do `λ₂ - λ₁ = ω²`, a zbiór macierzy unimodularnych `det = 1` jest
zamknięty na mnożenie. -/
theorem mumford_noether_kasowanie_wezlow {R : Type} [CommRing R]
    (lam1 lam2 ω_sq δ : R)
    (h_mumford : lam2 = 13 * lam1 - δ) (h_noether : 12 * lam1 = ω_sq + δ)
    {m : ℕ} (τ γ : Matrix (Fin m) (Fin m) R)
    (hτ : τ.det = 1) (hγ : γ.det = 1) :
    (lam2 - lam1 = ω_sq) ∧ (δ = 12 * lam2 - 13 * ω_sq) ∧ ((τ * γ).det = 1) := by
  have hω : ω_sq = 12 * lam1 - δ := by
    rw [h_noether]
    ring
  refine ⟨?_, ?_, ?_⟩
  · rw [h_mumford, hω]
    ring
  · rw [h_mumford, hω]
    ring
  · rw [Matrix.det_mul, hτ, hγ, one_mul]

private lemma complex_norm_sq_re_im (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  ring

private lemma complex_star_mul_self (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  apply Complex.ext
  · simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
      Complex.ofReal_re, neg_mul, sub_neg_eq_add, complex_norm_sq_re_im]
    ring
  · simp only [Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
      Complex.ofReal_im]
    ring

/-- **Bezmetryczna wariacyjna zasada klina `SL₂(ℂ)` (rozszerzenie `CompactionCore`):**
1. Każda transformacja unimodularna `α ν - β μ = 1` zachowuje klin `u₁v₂ - u₂v₁` oraz spełnia
   dokładną tożsamość Lagrange'a–Hadamarda
   `(‖tu‖² + ‖tu₂‖²)(‖tv‖² + ‖tv₂‖²) = |W|² + |⟨tu, tv⟩|² ≥ |W|²`.
2. Gdy `W ≠ 0`, jawny ścinający element unipotentny w `SL₂(ℂ)` osiąga równość `inf_{γ ∈ SL₂(ℂ)} = |W|²`
   przez dokładne zerowanie iloczynu skalarnego (`Gram–Schmidt`). -/
theorem wariacyjny_klin_sl2c_hadamard_infimum (u1 u2 v1 v2 : ℂ) :
    (∀ α β μ ν : ℂ, α * ν - β * μ = 1 →
      let tu1 : ℂ := α * u1 + β * v1
      let tu2 : ℂ := α * u2 + β * v2
      let tv1 : ℂ := μ * u1 + ν * v1
      let tv2 : ℂ := μ * u2 + ν * v2
      (tu1 * tv2 - tu2 * tv1 = u1 * v2 - u2 * v1) ∧
      ((‖tu1‖ ^ 2 + ‖tu2‖ ^ 2) * (‖tv1‖ ^ 2 + ‖tv2‖ ^ 2) =
        ‖u1 * v2 - u2 * v1‖ ^ 2 + ‖star tu1 * tv1 + star tu2 * tv2‖ ^ 2) ∧
      (‖u1 * v2 - u2 * v1‖ ^ 2 ≤
        (‖tu1‖ ^ 2 + ‖tu2‖ ^ 2) * (‖tv1‖ ^ 2 + ‖tv2‖ ^ 2))) ∧
    (u1 * v2 - u2 * v1 ≠ 0 →
      ∃ α β μ ν : ℂ, α * ν - β * μ = 1 ∧
        let tu1 : ℂ := α * u1 + β * v1
        let tu2 : ℂ := α * u2 + β * v2
        let tv1 : ℂ := μ * u1 + ν * v1
        let tv2 : ℂ := μ * u2 + ν * v2
        star tu1 * tv1 + star tu2 * tv2 = 0 ∧
        (‖tu1‖ ^ 2 + ‖tu2‖ ^ 2) * (‖tv1‖ ^ 2 + ‖tv2‖ ^ 2) = ‖u1 * v2 - u2 * v1‖ ^ 2) := by
  have hpart1 :
      ∀ α β μ ν : ℂ, α * ν - β * μ = 1 →
        let tu1 : ℂ := α * u1 + β * v1
        let tu2 : ℂ := α * u2 + β * v2
        let tv1 : ℂ := μ * u1 + ν * v1
        let tv2 : ℂ := μ * u2 + ν * v2
        (tu1 * tv2 - tu2 * tv1 = u1 * v2 - u2 * v1) ∧
        ((‖tu1‖ ^ 2 + ‖tu2‖ ^ 2) * (‖tv1‖ ^ 2 + ‖tv2‖ ^ 2) =
          ‖u1 * v2 - u2 * v1‖ ^ 2 + ‖star tu1 * tv1 + star tu2 * tv2‖ ^ 2) ∧
        (‖u1 * v2 - u2 * v1‖ ^ 2 ≤
          (‖tu1‖ ^ 2 + ‖tu2‖ ^ 2) * (‖tv1‖ ^ 2 + ‖tv2‖ ^ 2)) := by
    intro α β μ ν hdet tu1 tu2 tv1 tv2
    have hwedge : tu1 * tv2 - tu2 * tv1 = u1 * v2 - u2 * v1 := by
      have hfac : tu1 * tv2 - tu2 * tv1 = (α * ν - β * μ) * (u1 * v2 - u2 * v1) := by
        dsimp [tu1, tu2, tv1, tv2]
        ring
      rw [hfac, hdet, one_mul]
    have hlag :
        (‖tu1‖ ^ 2 + ‖tu2‖ ^ 2) * (‖tv1‖ ^ 2 + ‖tv2‖ ^ 2) =
          ‖u1 * v2 - u2 * v1‖ ^ 2 + ‖star tu1 * tv1 + star tu2 * tv2‖ ^ 2 := by
      rw [← hwedge]
      simp only [complex_norm_sq_re_im, Complex.sub_re, Complex.sub_im,
        Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.star_def, Complex.conj_re, Complex.conj_im]
      ring
    have hineq :
        ‖u1 * v2 - u2 * v1‖ ^ 2 ≤ (‖tu1‖ ^ 2 + ‖tu2‖ ^ 2) * (‖tv1‖ ^ 2 + ‖tv2‖ ^ 2) := by
      have hsq : 0 ≤ ‖star tu1 * tv1 + star tu2 * tv2‖ ^ 2 := sq_nonneg _
      linarith [hlag, hsq]
    exact ⟨hwedge, hlag, hineq⟩
  refine ⟨hpart1, fun hW => ?_⟩
  have hu_pos : 0 < ‖u1‖ ^ 2 + ‖u2‖ ^ 2 := by
    by_contra hle
    have hle0 : ‖u1‖ ^ 2 + ‖u2‖ ^ 2 ≤ 0 := not_lt.mp hle
    have hn1 : ‖u1‖ ^ 2 = 0 := by linarith [sq_nonneg ‖u1‖, sq_nonneg ‖u2‖]
    have hn2 : ‖u2‖ ^ 2 = 0 := by linarith [sq_nonneg ‖u1‖, sq_nonneg ‖u2‖]
    have hu1 : u1 = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hn1)
    have hu2 : u2 = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hn2)
    apply hW
    rw [hu1, hu2]
    ring
  let U : ℂ := ((‖u1‖ ^ 2 + ‖u2‖ ^ 2 : ℝ) : ℂ)
  have hU_ne : U ≠ 0 := Complex.ofReal_ne_zero.mpr hu_pos.ne'
  have hU_eq : star u1 * u1 + star u2 * u2 = U := by
    rw [complex_star_mul_self, complex_star_mul_self]
    dsimp [U]
    push_cast
    rfl
  let μ : ℂ := -(star u1 * v1 + star u2 * v2) / U
  have horth :
      star (1 * u1 + 0 * v1) * (μ * u1 + 1 * v1) +
        star (1 * u2 + 0 * v2) * (μ * u2 + 1 * v2) = 0 := by
    dsimp [μ]
    calc
      star (1 * u1 + 0 * v1) * ((-(star u1 * v1 + star u2 * v2) / U) * u1 + 1 * v1) +
          star (1 * u2 + 0 * v2) * ((-(star u1 * v1 + star u2 * v2) / U) * u2 + 1 * v2)
        = (-(star u1 * v1 + star u2 * v2) / U) * (star u1 * u1 + star u2 * u2) +
            (star u1 * v1 + star u2 * v2) := by
              simp only [one_mul, zero_mul, add_zero]
              ring
      _ = (-(star u1 * v1 + star u2 * v2) / U) * U + (star u1 * v1 + star u2 * v2) := by
            rw [hU_eq]
      _ = 0 := by
            field_simp [hU_ne]
            ring
  refine ⟨1, 0, μ, 1, by ring, horth, ?_⟩
  have hstep := (hpart1 1 0 μ 1 (by ring)).2.1
  simpa only [horth, norm_zero, zero_pow (by norm_num : 2 ≠ 0), add_zero] using hstep

/-- **Bezpośredni atak na `EffectiveAbc`: trójdrożne prawo podzielności defektu addytywności,
bezwarunkowe `abc` na składnikach bezkwadratowych (`rad a = a ∧ rad b = b`) oraz skok Reyssata `-13·23⁴`:**
1. Dla każdej względnie pierwszej trójki `a + b = c`, oprócz `W_ab`, defekt `Δ_add = c' - (a' + b')`
   przenosi bezwarunkowo pełną podzielność bezradykalnych jąder również na pary `(a, c)` i `(b, c)`.
2. Dla każdej trójki względnie pierwszej bezkwadratowej zachodzi `c < 2 · rad(abc)`. -/
theorem wronskian_potrojny_defekt_addytywnosci_abc :
    (∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
      let W_ab : ℤ := (a : ℤ) * (GrafPokrycWynikan.pochodnaArytm b : ℤ) -
        (GrafPokrycWynikan.pochodnaArytm a : ℤ) * (b : ℤ)
      let Δ_add : ℤ := (GrafPokrycWynikan.pochodnaArytm c : ℤ) -
        ((GrafPokrycWynikan.pochodnaArytm a : ℤ) + (GrafPokrycWynikan.pochodnaArytm b : ℤ))
      (((a * b) / GrafPokrycWynikan.radykal (a * b) : ℕ) : ℤ) ∣ W_ab ∧
      (((a * c) / GrafPokrycWynikan.radykal (a * c) : ℕ) : ℤ) ∣ (W_ab + (a : ℤ) * Δ_add) ∧
      (((b * c) / GrafPokrycWynikan.radykal (b * c) : ℕ) : ℤ) ∣ (W_ab - (b : ℤ) * Δ_add) ∧
      (W_ab + (a : ℤ) * Δ_add ≠ 0 →
        a * c ≤ (W_ab + (a : ℤ) * Δ_add).natAbs * GrafPokrycWynikan.radykal (a * b * c))) ∧
    (∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
      GrafPokrycWynikan.radykal a = a → GrafPokrycWynikan.radykal b = b →
      c < 2 * GrafPokrycWynikan.radykal (a * b * c)) ∧
    ((2 : ℤ) * (GrafPokrycWynikan.pochodnaArytm (3 ^ 10 * 109) : ℤ) -
        (GrafPokrycWynikan.pochodnaArytm 2 : ℤ) * ((3 ^ 10 * 109 : ℕ) : ℤ) +
      2 * ((GrafPokrycWynikan.pochodnaArytm (23 ^ 5) : ℤ) -
        ((GrafPokrycWynikan.pochodnaArytm 2 : ℤ) +
          (GrafPokrycWynikan.pochodnaArytm (3 ^ 10 * 109) : ℤ))) = -13 * ((23 ^ 4 : ℕ) : ℤ)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b c ha hb habc hcop W_ab Δ_add
    have hc_pos : 0 < c := by omega
    have hcop_ac : Nat.Coprime a c := by
      rw [← habc, add_comm a b]
      exact Nat.coprime_add_self_right.mpr hcop
    have hcop_bc : Nat.Coprime b c := by
      rw [← habc]
      exact Nat.coprime_add_self_right.mpr hcop.symm
    have hcZ : (c : ℤ) = (a : ℤ) + (b : ℤ) := by exact_mod_cast habc.symm
    have hWac_eq :
        W_ab + (a : ℤ) * Δ_add =
          (a : ℤ) * (GrafPokrycWynikan.pochodnaArytm c : ℤ) -
            (GrafPokrycWynikan.pochodnaArytm a : ℤ) * (c : ℤ) := by
      dsimp [W_ab, Δ_add]
      rw [hcZ]
      ring
    have hWbc_eq :
        W_ab - (b : ℤ) * Δ_add =
          -((b : ℤ) * (GrafPokrycWynikan.pochodnaArytm c : ℤ) -
            (GrafPokrycWynikan.pochodnaArytm b : ℤ) * (c : ℤ)) := by
      dsimp [W_ab, Δ_add]
      rw [hcZ]
      ring
    have hd1 := wronskian_arytmetyczny_podzielnosc_ab ha hb hcop
    have hd2 : (((a * c) / GrafPokrycWynikan.radykal (a * c) : ℕ) : ℤ) ∣
        (W_ab + (a : ℤ) * Δ_add) := by
      rw [hWac_eq]
      exact wronskian_arytmetyczny_podzielnosc_ab ha hc_pos hcop_ac
    have hd3 : (((b * c) / GrafPokrycWynikan.radykal (b * c) : ℕ) : ℤ) ∣
        (W_ab - (b : ℤ) * Δ_add) := by
      rw [hWbc_eq]
      exact dvd_neg.mpr (wronskian_arytmetyczny_podzielnosc_ab hb hc_pos hcop_bc)
    refine ⟨hd1, hd2, hd3, fun hWne => ?_⟩
    have hdvd_nat :
        (a * c) / GrafPokrycWynikan.radykal (a * c) ∣ (W_ab + (a : ℤ) * Δ_add).natAbs :=
      Int.natCast_dvd.mp hd2
    have hle :
        (a * c) / GrafPokrycWynikan.radykal (a * c) ≤ (W_ab + (a : ℤ) * Δ_add).natAbs :=
      Nat.le_of_dvd (Int.natAbs_pos.mpr hWne) hdvd_nat
    have hmul :
        ((a * c) / GrafPokrycWynikan.radykal (a * c)) * GrafPokrycWynikan.radykal (a * c) ≤
          (W_ab + (a : ℤ) * Δ_add).natAbs * GrafPokrycWynikan.radykal (a * c) :=
      Nat.mul_le_mul_right _ hle
    rw [Nat.div_mul_cancel (GrafPokrycWynikan.radykal_dvd (a * c))] at hmul
    have hsub : (a * c).primeFactors ⊆ (a * b * c).primeFactors :=
      Nat.primeFactors_mono ⟨b, by ring⟩
        (mul_ne_zero (mul_ne_zero ha.ne' hb.ne') hc_pos.ne')
    have hrad_dvd :
        GrafPokrycWynikan.radykal (a * c) ∣ GrafPokrycWynikan.radykal (a * b * c) := by
      unfold GrafPokrycWynikan.radykal
      exact Finset.prod_dvd_prod_of_subset _ _ _ hsub
    have hrad_le : GrafPokrycWynikan.radykal (a * c) ≤ GrafPokrycWynikan.radykal (a * b * c) :=
      Nat.le_of_dvd (radykal_pos _) hrad_dvd
    exact le_trans hmul (Nat.mul_le_mul_left _ hrad_le)
  · intro a b c ha hb habc hcop hrada hradb
    have hc_ge2 : 2 ≤ c := by omega
    have hc_ne0 : c ≠ 0 := by omega
    have hc_ne1 : c ≠ 1 := by omega
    have hcop_ac : Nat.Coprime a c := by
      rw [← habc, add_comm a b]
      exact Nat.coprime_add_self_right.mpr hcop
    have hcop_bc : Nat.Coprime b c := by
      rw [← habc]
      exact Nat.coprime_add_self_right.mpr hcop.symm
    have hcop_abc : Nat.Coprime (a * b) c := hcop_ac.mul_left hcop_bc
    have hrad_abc :
        GrafPokrycWynikan.radykal (a * b * c) =
          a * b * GrafPokrycWynikan.radykal c := by
      rw [radykal_mul_coprime (mul_ne_zero ha.ne' hb.ne') hc_ne0 hcop_abc,
        radykal_mul_coprime ha.ne' hb.ne' hcop, hrada, hradb]
    have hmin_prime : c.minFac.Prime := Nat.minFac_prime hc_ne1
    have hmin_dvd_rad : c.minFac ∣ GrafPokrycWynikan.radykal c := by
      unfold GrafPokrycWynikan.radykal
      exact Finset.dvd_prod_of_mem _
        (Nat.mem_primeFactors.mpr ⟨hmin_prime, Nat.minFac_dvd c, hc_ne0⟩)
    have hmin_le_rad : c.minFac ≤ GrafPokrycWynikan.radykal c :=
      Nat.le_of_dvd (radykal_pos c) hmin_dvd_rad
    have hradc_ge2 : 2 ≤ GrafPokrycWynikan.radykal c :=
      le_trans hmin_prime.two_le hmin_le_rad
    have h2rad : 4 * (a * b) ≤ 2 * GrafPokrycWynikan.radykal (a * b * c) := by
      rw [hrad_abc]
      nlinarith
    have hsum_le : a + b ≤ 2 * (a * b) := by
      nlinarith
    omega
  · have hrey := reyssat_wronskian_bariera_addytywna
    have hda : GrafPokrycWynikan.pochodnaArytm 2 = 1 := hrey.1
    have hdb : GrafPokrycWynikan.pochodnaArytm (3 ^ 10 * 109) = 21513519 := hrey.2.1
    have hdc : GrafPokrycWynikan.pochodnaArytm (23 ^ 5) = 1399205 := hrey.2.2.1
    rw [hda, hdb, hdc]
    norm_num

/-- **Most Mumforda–Noethera–Parshina do pełnej `EffectiveAbc`:**
jeżeli dowolne oszacowanie arytmetyczne dostarcza parametrów `(λ₁, λ₂, ω², δ)` spełniających
tożsamości Mumforda–Noethera (`λ₂ = 13 λ₁ - δ`, `12 λ₁ = ω² + δ`), związanie `q · log c ≤ ω²`
oraz nierówność typu Arakelowa `λ₂ - λ₁ < q · log K + p · log rad(abc)`, to natychmiast wynika
z nich `HipotezaAbcWykladnik p q K`. -/
theorem mumford_noether_parshin_most_do_abc {p q K : ℕ} (hK : 0 < K)
    (hbridge : ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
      ∃ lam1 lam2 ω_sq δ : ℝ,
        lam2 = 13 * lam1 - δ ∧
        12 * lam1 = ω_sq + δ ∧
        (q : ℝ) * Real.log (c : ℝ) ≤ ω_sq ∧
        lam2 - lam1 < (q : ℝ) * Real.log (K : ℝ) +
          (p : ℝ) * Real.log (GrafPokrycWynikan.radykal (a * b * c) : ℝ)) :
    GrafPokrycWynikan.HipotezaAbcWykladnik p q K := by
  intro a b c ha hb habc hcop
  rcases hbridge a b c ha hb habc hcop with ⟨lam1, lam2, ω_sq, δ, hm, hn, hlow, hup⟩
  have hdiff : lam2 - lam1 = ω_sq := by linarith
  have hlog_lt :
      (q : ℝ) * Real.log (c : ℝ) <
        (q : ℝ) * Real.log (K : ℝ) +
          (p : ℝ) * Real.log (GrafPokrycWynikan.radykal (a * b * c) : ℝ) := by
    linarith
  have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (by omega : 0 < c)
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hr_pos : (0 : ℝ) < (GrafPokrycWynikan.radykal (a * b * c) : ℝ) := by
    exact_mod_cast radykal_pos (a * b * c)
  have hcq_pos : (0 : ℝ) < ((c ^ q : ℕ) : ℝ) := by
    rw [Nat.cast_pow]
    positivity
  have hKq_pos : (0 : ℝ) < ((K ^ q : ℕ) : ℝ) := by
    rw [Nat.cast_pow]
    positivity
  have hrp_pos : (0 : ℝ) < ((GrafPokrycWynikan.radykal (a * b * c) ^ p : ℕ) : ℝ) := by
    rw [Nat.cast_pow]
    positivity
  have hrhs_pos :
      (0 : ℝ) < ((K ^ q * GrafPokrycWynikan.radykal (a * b * c) ^ p : ℕ) : ℝ) := by
    rw [Nat.cast_mul]
    exact mul_pos hKq_pos hrp_pos
  have hlhs : Real.log (((c ^ q : ℕ) : ℝ)) = (q : ℝ) * Real.log (c : ℝ) := by
    rw [Nat.cast_pow, Real.log_pow]
  have hrhs :
      Real.log (((K ^ q * GrafPokrycWynikan.radykal (a * b * c) ^ p : ℕ) : ℝ)) =
        (q : ℝ) * Real.log (K : ℝ) +
          (p : ℝ) * Real.log (GrafPokrycWynikan.radykal (a * b * c) : ℝ) := by
    rw [Nat.cast_mul, Real.log_mul hKq_pos.ne' hrp_pos.ne', Nat.cast_pow, Nat.cast_pow,
      Real.log_pow, Real.log_pow]
  have hexp_lt :
      Real.exp (Real.log (((c ^ q : ℕ) : ℝ))) <
        Real.exp (Real.log (((K ^ q * GrafPokrycWynikan.radykal (a * b * c) ^ p : ℕ) : ℝ))) :=
    Real.exp_lt_exp.mpr (by rw [hlhs, hrhs]; exact hlog_lt)
  rw [Real.exp_log hcq_pos, Real.exp_log hrhs_pos] at hexp_lt
  exact_mod_cast hexp_lt

/-- **Krawędź efektywnej `abc` o wykładniku `2` (jak `n = 0` w `AbcInequalityRationals`):**
każde rozwiązanie równania Fermata stopnia `n ≥ 7` wymusza `z^(n - 6) < K` oraz `2 ≤ K`. -/
theorem krawedz_abc_wykladnik2_do_fermata_n7 {K : ℕ}
    (habc : GrafPokrycWynikan.HipotezaAbcWykladnik 2 1 K)
    {x y z n : ℕ} (hx : 0 < x) (hy : 0 < y) (hz : 2 ≤ z) (hn : 7 ≤ n)
    (hcop : Nat.Coprime x y) (hflt : x ^ n + y ^ n = z ^ n) :
    z ^ (n - 6) < K ∧ 2 ≤ K := by
  have hxpow_pos : 0 < x ^ n := pow_pos hx n
  have hypow_pos : 0 < y ^ n := pow_pos hy n
  have hmain := habc (x ^ n) (y ^ n) (z ^ n) hxpow_pos hypow_pos hflt (hcop.pow n n)
  have hrad :
      GrafPokrycWynikan.radykal (x ^ n * y ^ n * z ^ n) ≤ x * y * z :=
    GrafPokrycWynikan.radykal_poteg_iloczynu_le (m := n) (n := n) (k := n) hx.ne' hy.ne' (by omega)
  have hxz_pow : x ^ n < z ^ n := by rw [← hflt]; exact Nat.lt_add_of_pos_right hypow_pos
  have hyz_pow : y ^ n < z ^ n := by rw [← hflt]; exact Nat.lt_add_of_pos_left hxpow_pos
  have hn_pos : 0 < n := by omega
  have hxz : x ≤ z := Nat.le_of_lt ((Nat.pow_lt_pow_iff_left hn_pos.ne').mp hxz_pow)
  have hyz : y ≤ z := Nat.le_of_lt ((Nat.pow_lt_pow_iff_left hn_pos.ne').mp hyz_pow)
  have hxyz : x * y * z ≤ z ^ 3 := by
    calc
      x * y * z ≤ z * z * z := Nat.mul_le_mul_right z (Nat.mul_le_mul hxz hyz)
      _ = z ^ 3 := by ring
  have hrad2 :
      GrafPokrycWynikan.radykal (x ^ n * y ^ n * z ^ n) ^ 2 ≤ z ^ 6 := by
    calc
      GrafPokrycWynikan.radykal (x ^ n * y ^ n * z ^ n) ^ 2 ≤ (x * y * z) ^ 2 :=
        Nat.pow_le_pow_left hrad 2
      _ ≤ (z ^ 3) ^ 2 := Nat.pow_le_pow_left hxyz 2
      _ = z ^ 6 := by ring
  have hlt_full : z ^ n < K * z ^ 6 := by
    calc
      z ^ n = (z ^ n) ^ 1 := (pow_one _).symm
      _ < K ^ 1 * GrafPokrycWynikan.radykal (x ^ n * y ^ n * z ^ n) ^ 2 := hmain
      _ = K * GrafPokrycWynikan.radykal (x ^ n * y ^ n * z ^ n) ^ 2 := by rw [pow_one]
      _ ≤ K * z ^ 6 := Nat.mul_le_mul_left K hrad2
  have hsplit : z ^ n = z ^ (n - 6) * z ^ 6 := by
    rw [← pow_add, show n - 6 + 6 = n by omega]
  rw [hsplit] at hlt_full
  have h1 : z ^ (n - 6) < K := Nat.lt_of_mul_lt_mul_right hlt_full
  have h2_le : 2 ≤ z ^ (n - 6) :=
    le_trans hz (Nat.le_self_pow (by omega : n - 6 ≠ 0) z)
  exact ⟨h1, le_trans h2_le h1.le⟩

private lemma dirichlet_char_norm_le_one {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) (a : ZMod N) : ‖χ a‖ ≤ 1 := by
  by_cases ha : IsUnit a
  · rcases ha with ⟨u, rfl⟩
    have hu : (u : ZMod N) ^ Fintype.card (ZMod N)ˣ = 1 := by
      rw [← Units.val_pow_eq_pow_val, pow_card_eq_one, Units.val_one]
    have hpow1 : χ (u : ZMod N) ^ Fintype.card (ZMod N)ˣ = 1 := by
      rw [← map_pow, hu, map_one]
    have hnorm_pow : ‖χ (u : ZMod N)‖ ^ Fintype.card (ZMod N)ˣ = 1 := by
      rw [← norm_pow, hpow1, norm_one]
    by_contra hgt
    have h1 : 1 < ‖χ (u : ZMod N)‖ := not_le.mp hgt
    have hgt_pow : 1 < ‖χ (u : ZMod N)‖ ^ Fintype.card (ZMod N)ˣ :=
      one_lt_pow₀ h1 (Fintype.card_pos).ne'
    linarith
  · rw [MulChar.map_nonunit χ ha, norm_zero]
    norm_num

/-- **Bezpośredni atak na `Conjecture_DirichletGRH` (Euler, Frobenius `√p`, Hadamard & Weil–Li):**
1. Każdy skończony iloczyn Eulera Dirichleta `∏_{p ∈ S} (1 - χ(p) p^(-s))` jest ściśle niezerowy
   w otwartej półpłaszczyźnie `Re s > 0` (każde zero w pasie pochodzi z granicy `S → ∞`).
2. Pojedynczy czynnik Frobeniusa z obrotem unitarnym `‖ζ‖ = 1` i promieniem `‖α‖ = √p` wymusza
   bezwarunkowo `Re s = ½`.
3. Jądro trygonometryczne Hadamarda–de la Vallée Poussina spełnia `3 + 4 cos θ + cos(2θ) = 2(1 + cos θ)² ≥ 0`.
4. `Conjecture_DirichletGRH` jest równoważna nieujemności każdego dodatnio ważonego pakietu falowego Weila–Li. -/
theorem skonczony_iloczyn_eulera_i_jadro_hadamarda_grh :
    (∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (S : Finset ℕ),
      (∀ p ∈ S, p.Prime) →
      ∀ s : ℂ, 0 < s.re →
        (∏ p ∈ S, (1 - χ p * ((p : ℕ) : ℂ) ^ (-s))) ≠ 0) ∧
    (∀ (p : ℕ), p.Prime → ∀ (ζ α s : ℂ),
      ‖ζ‖ = 1 → ‖α‖ = Real.sqrt (p : ℝ) →
      1 - ζ * α * ((p : ℕ) : ℂ) ^ (-s) = 0 →
      s.re = 1 / 2) ∧
    (∀ θ : ℝ,
      3 + 4 * Real.cos θ + Real.cos (2 * θ) = 2 * (1 + Real.cos θ) ^ 2 ∧
      0 ≤ 3 + 4 * Real.cos θ + Real.cos (2 * θ)) ∧
    (GrafPokrycWynikan.UogolnionaHipotezaRiemannaDirichlet ↔
      (∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N),
        χ.IsPrimitive →
        ∀ (s : ℂ),
          DirichletCharacter.LFunction χ s = 0 →
          (¬ ∃ n : ℕ, s = -2 * (n + 1)) →
          (N ≠ 1 → ¬ ∃ n : ℕ, s = -2 * n - 1) →
          (N ≠ 1 → s ≠ 0) →
          s ≠ 1 →
          ∀ (T : Finset ℕ) (w : ℕ → ℝ), (∀ n ∈ T, 0 ≤ w n) →
            0 ≤ ∑ n ∈ T, w n * ((1 - (1 - 1 / s) ^ n) + (1 - (1 - 1 / (1 - s)) ^ n)).re)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro N _ χ S hS s hs_pos
    refine Finset.prod_ne_zero_iff.mpr fun p hp => ?_
    have hp_prime : p.Prime := hS p hp
    have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.one_lt
    have hp0 : (0 : ℝ) < (p : ℝ) := lt_trans zero_lt_one hp1
    have hnorm_cpow : ‖((p : ℕ) : ℂ) ^ (-s)‖ = (p : ℝ) ^ (-s.re) := by
      have hc_eq : ((p : ℕ) : ℂ) = ((p : ℝ) : ℂ) := by norm_cast
      rw [hc_eq, Complex.norm_cpow_eq_rpow_re_of_pos hp0]
      simp
    have hrpow_lt1 : (p : ℝ) ^ (-s.re) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg hp1 (neg_lt_zero.mpr hs_pos)
    have hchi_le : ‖χ (p : ZMod N)‖ ≤ 1 := dirichlet_char_norm_le_one χ (p : ZMod N)
    have hterm_lt1 : ‖χ p * ((p : ℕ) : ℂ) ^ (-s)‖ < 1 := by
      rw [norm_mul, hnorm_cpow]
      have hpr_nonneg : 0 ≤ (p : ℝ) ^ (-s.re) := Real.rpow_nonneg hp0.le _
      exact lt_of_le_of_lt (mul_le_of_le_one_left hpr_nonneg hchi_le) hrpow_lt1
    intro hzero
    have heq1 : χ p * ((p : ℕ) : ℂ) ^ (-s) = 1 := (sub_eq_zero.mp hzero).symm
    rw [heq1, norm_one] at hterm_lt1
    exact lt_irrefl _ hterm_lt1
  · intro p hp ζ α s hζ hα hfac
    have heq1 : ζ * α * ((p : ℕ) : ℂ) ^ (-s) = 1 := (sub_eq_zero.mp hfac).symm
    have hnorm1 : ‖ζ‖ * ‖α‖ * ‖((p : ℕ) : ℂ) ^ (-s)‖ = 1 := by
      calc
        ‖ζ‖ * ‖α‖ * ‖((p : ℕ) : ℂ) ^ (-s)‖
          = ‖ζ * α * ((p : ℕ) : ℂ) ^ (-s)‖ := by rw [norm_mul, norm_mul]
        _ = ‖(1 : ℂ)‖ := by rw [heq1]
        _ = 1 := norm_one
    have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
    have hp0 : (0 : ℝ) < (p : ℝ) := lt_trans zero_lt_one hp1
    have hnorm_cpow : ‖((p : ℕ) : ℂ) ^ (-s)‖ = (p : ℝ) ^ (-s.re) := by
      have hc_eq : ((p : ℕ) : ℂ) = ((p : ℝ) : ℂ) := by norm_cast
      rw [hc_eq, Complex.norm_cpow_eq_rpow_re_of_pos hp0]
      simp
    rw [hζ, hα, hnorm_cpow, one_mul, Real.sqrt_eq_rpow, ← Real.rpow_add hp0] at hnorm1
    have hlog := congrArg Real.log hnorm1
    rw [Real.log_rpow hp0, Real.log_one] at hlog
    have hlog_ne : Real.log (p : ℝ) ≠ 0 := (Real.log_pos hp1).ne'
    rcases mul_eq_zero.mp hlog with hexp0 | hlog0
    · linarith
    · exact absurd hlog0 hlog_ne
  · intro θ
    have hid : 3 + 4 * Real.cos θ + Real.cos (2 * θ) = 2 * (1 + Real.cos θ) ^ 2 := by
      rw [Real.cos_two_mul]
      ring
    refine ⟨hid, ?_⟩
    rw [hid]
    positivity
  · constructor
    · intro hgrh N _ χ hχ s hL hte hto hne0 hne1 T w hw
      have hall := (dirichlet_grh_iff_weil_li_dodatniosc.mp hgrh) N χ hχ s hL hte hto hne0 hne1
      refine Finset.sum_nonneg fun n hn => ?_
      exact mul_nonneg (hw n hn) (by simpa only [wkladCzworakiLi] using hall n)
    · intro hpack
      refine dirichlet_grh_iff_weil_li_dodatniosc.mpr fun N _ χ hχ s hL hte hto hne0 hne1 n => ?_
      have hsingle := hpack N χ hχ s hL hte hto hne0 hne1 ({n} : Finset ℕ) (fun _ => 1)
        (fun _ _ => zero_le_one)
      simp only [Finset.sum_singleton, one_mul] at hsingle
      simpa only [wkladCzworakiLi] using hsingle

/-- **Zbiorcze twierdzenie Fali 1.9 (`Goal_26` — Most Mumforda–Noethera, Klin `SL₂(ℂ)` i Atak na `abc` & `GRH`):**
spaja algebraiczne kasowanie osobliwych węzłów Mumforda–Noethera + zamknięcie `SL_m`,
wariacyjne osiąganie `inf_{SL₂(ℂ)} = |W|²`, trójdrożną podzielność defektu Wronskiana i `abc`
na składnikach bezkwadratowych, most Mumforda–Noethera–Parshina do `EffectiveAbc`, granicę Fermata `n ≥ 7`
przy wykładniku `2` oraz bezpośredni atak Eulera–Frobeniusa–Hadamarda–Weila–Li na `DirichletGRH`. -/
theorem atak_mumford_noether_abc_grh_zestaw :
    (∀ (lam1 lam2 ω_sq δ : ℝ),
      lam2 = 13 * lam1 - δ → 12 * lam1 = ω_sq + δ →
      ∀ (m : ℕ) (τ γ : Matrix (Fin m) (Fin m) ℝ), τ.det = 1 → γ.det = 1 →
      (lam2 - lam1 = ω_sq) ∧ (δ = 12 * lam2 - 13 * ω_sq) ∧ ((τ * γ).det = 1)) ∧
    (∀ u1 u2 v1 v2 : ℂ,
      (∀ α β μ ν : ℂ, α * ν - β * μ = 1 →
        let tu1 : ℂ := α * u1 + β * v1
        let tu2 : ℂ := α * u2 + β * v2
        let tv1 : ℂ := μ * u1 + ν * v1
        let tv2 : ℂ := μ * u2 + ν * v2
        (tu1 * tv2 - tu2 * tv1 = u1 * v2 - u2 * v1) ∧
        ((‖tu1‖ ^ 2 + ‖tu2‖ ^ 2) * (‖tv1‖ ^ 2 + ‖tv2‖ ^ 2) =
          ‖u1 * v2 - u2 * v1‖ ^ 2 + ‖star tu1 * tv1 + star tu2 * tv2‖ ^ 2) ∧
        (‖u1 * v2 - u2 * v1‖ ^ 2 ≤
          (‖tu1‖ ^ 2 + ‖tu2‖ ^ 2) * (‖tv1‖ ^ 2 + ‖tv2‖ ^ 2))) ∧
      (u1 * v2 - u2 * v1 ≠ 0 →
        ∃ α β μ ν : ℂ, α * ν - β * μ = 1 ∧
          let tu1 : ℂ := α * u1 + β * v1
          let tu2 : ℂ := α * u2 + β * v2
          let tv1 : ℂ := μ * u1 + ν * v1
          let tv2 : ℂ := μ * u2 + ν * v2
          star tu1 * tv1 + star tu2 * tv2 = 0 ∧
          (‖tu1‖ ^ 2 + ‖tu2‖ ^ 2) * (‖tv1‖ ^ 2 + ‖tv2‖ ^ 2) = ‖u1 * v2 - u2 * v1‖ ^ 2)) ∧
    ((∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
      let W_ab : ℤ := (a : ℤ) * (GrafPokrycWynikan.pochodnaArytm b : ℤ) -
        (GrafPokrycWynikan.pochodnaArytm a : ℤ) * (b : ℤ)
      let Δ_add : ℤ := (GrafPokrycWynikan.pochodnaArytm c : ℤ) -
        ((GrafPokrycWynikan.pochodnaArytm a : ℤ) + (GrafPokrycWynikan.pochodnaArytm b : ℤ))
      (((a * b) / GrafPokrycWynikan.radykal (a * b) : ℕ) : ℤ) ∣ W_ab ∧
      (((a * c) / GrafPokrycWynikan.radykal (a * c) : ℕ) : ℤ) ∣ (W_ab + (a : ℤ) * Δ_add) ∧
      (((b * c) / GrafPokrycWynikan.radykal (b * c) : ℕ) : ℤ) ∣ (W_ab - (b : ℤ) * Δ_add) ∧
      (W_ab + (a : ℤ) * Δ_add ≠ 0 →
        a * c ≤ (W_ab + (a : ℤ) * Δ_add).natAbs * GrafPokrycWynikan.radykal (a * b * c))) ∧
     (∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
      GrafPokrycWynikan.radykal a = a → GrafPokrycWynikan.radykal b = b →
      c < 2 * GrafPokrycWynikan.radykal (a * b * c)) ∧
     ((2 : ℤ) * (GrafPokrycWynikan.pochodnaArytm (3 ^ 10 * 109) : ℤ) -
        (GrafPokrycWynikan.pochodnaArytm 2 : ℤ) * ((3 ^ 10 * 109 : ℕ) : ℤ) +
      2 * ((GrafPokrycWynikan.pochodnaArytm (23 ^ 5) : ℤ) -
        ((GrafPokrycWynikan.pochodnaArytm 2 : ℤ) +
          (GrafPokrycWynikan.pochodnaArytm (3 ^ 10 * 109) : ℤ))) = -13 * ((23 ^ 4 : ℕ) : ℤ))) ∧
    (∀ p q K : ℕ, 0 < K →
      (∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
        ∃ lam1 lam2 ω_sq δ : ℝ,
          lam2 = 13 * lam1 - δ ∧
          12 * lam1 = ω_sq + δ ∧
          (q : ℝ) * Real.log (c : ℝ) ≤ ω_sq ∧
          lam2 - lam1 < (q : ℝ) * Real.log (K : ℝ) +
            (p : ℝ) * Real.log (GrafPokrycWynikan.radykal (a * b * c) : ℝ)) →
      GrafPokrycWynikan.HipotezaAbcWykladnik p q K) ∧
    (∀ K x y z n : ℕ,
      GrafPokrycWynikan.HipotezaAbcWykladnik 2 1 K →
      0 < x → 0 < y → 2 ≤ z → 7 ≤ n → Nat.Coprime x y → x ^ n + y ^ n = z ^ n →
      z ^ (n - 6) < K ∧ 2 ≤ K) ∧
    ((∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (S : Finset ℕ),
      (∀ p ∈ S, p.Prime) →
      ∀ s : ℂ, 0 < s.re →
        (∏ p ∈ S, (1 - χ p * ((p : ℕ) : ℂ) ^ (-s))) ≠ 0) ∧
     (∀ (p : ℕ), p.Prime → ∀ (ζ α s : ℂ),
      ‖ζ‖ = 1 → ‖α‖ = Real.sqrt (p : ℝ) →
      1 - ζ * α * ((p : ℕ) : ℂ) ^ (-s) = 0 →
      s.re = 1 / 2) ∧
     (∀ θ : ℝ,
      3 + 4 * Real.cos θ + Real.cos (2 * θ) = 2 * (1 + Real.cos θ) ^ 2 ∧
      0 ≤ 3 + 4 * Real.cos θ + Real.cos (2 * θ)) ∧
     (GrafPokrycWynikan.UogolnionaHipotezaRiemannaDirichlet ↔
      (∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N),
        χ.IsPrimitive →
        ∀ (s : ℂ),
          DirichletCharacter.LFunction χ s = 0 →
          (¬ ∃ n : ℕ, s = -2 * (n + 1)) →
          (N ≠ 1 → ¬ ∃ n : ℕ, s = -2 * n - 1) →
          (N ≠ 1 → s ≠ 0) →
          s ≠ 1 →
          ∀ (T : Finset ℕ) (w : ℕ → ℝ), (∀ n ∈ T, 0 ≤ w n) →
            0 ≤ ∑ n ∈ T, w n * ((1 - (1 - 1 / s) ^ n) + (1 - (1 - 1 / (1 - s)) ^ n)).re))) :=
  ⟨fun lam1 lam2 ω_sq δ hm hn _m τ γ hτ hγ =>
     mumford_noether_kasowanie_wezlow lam1 lam2 ω_sq δ hm hn τ γ hτ hγ,
   wariacyjny_klin_sl2c_hadamard_infimum,
   wronskian_potrojny_defekt_addytywnosci_abc,
   fun _ _ _ hK hbridge => mumford_noether_parshin_most_do_abc hK hbridge,
   fun _ _ _ _ _ habc hx hy hz hn hcop hflt =>
     krawedz_abc_wykladnik2_do_fermata_n7 habc hx hy hz hn hcop hflt,
   skonczony_iloczyn_eulera_i_jadro_hadamarda_grh⟩

end LekcjaModulo.LabAbcGRH
