/-
Copyright (c) 2026 Szymon Fiedorowicz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Szymon Fiedorowicz
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic
import LekcjaModulo.SilnikFizyczny
import LekcjaModulo.AtomyMendelejew
import TorusPhysics.Branch3_EmergentPhysics.MatrixHilbertAndTsirelson

/-!
# Branch III — SU(2) Equator χ = 1/8, Runge–Lenz SO(4) Atom, Wilson Loops & Penrose Twistors

Wave 2.0 modular proof unit (extracted from `LekcjaModulo.FizykaNoweMosty`).
Proves ★ Open Problem 43 `χ = 1/8` (`Goal_10`), Pauli `SO(4)` Hydrogen (`Goal_09`),
non-abelian `U(N)/SU(N)` Wilson plaquettes, and Penrose twistor null geodesics.
-/

set_option autoImplicit false

namespace LekcjaModulo.FizykaNoweMosty

open Complex Real Finset

/-! ## 2. Rozwiązanie Zadania 43 (`SU(2)`-niezmienniczy wybór `χ = ⅛`) -/

/-- Wyznacznik antysymetryczny pary spinorów `(u₁ v₂ − u₂ v₁)` na `ℂ²`. -/
def detSpinor (u v : ℂ × ℂ) : ℂ :=
  u.1 * v.2 - u.2 * v.1

/-- Działanie globalnej lub lokalnej macierzy `SU(2)` w parametrach Cayleya–Kleina na spinor `ℂ²`. -/
def akcjaSU2 (a b : ℂ) (u : ℂ × ℂ) : ℂ × ℂ :=
  (a * u.1 - star b * u.2, b * u.1 + star a * u.2)

/-- **Rozwiązanie otwartej luki Zadania 43 (Księga IV):**
w przeciwieństwie do niesymetrycznej nieliniowości składowej, dwuspinorowy wyznacznik `detSpinor u v`
jest ściśle niezmienniczy pod całym `SU(2)`, a jednocześnie w obecności holonomii frustracji
`Φ = ½` energia oddziaływania `−‖detSpinor u(χ) v(χ)‖²` przyjmuje globalne minimum `−R⁴`
i na przedziale `[0, ¼]` wybiera dokładnie równik `χ = ⅛` obrotu! -/
theorem zadanie43_su2_niezmienniczy_wybor_chi_jedna_osma (a b : ℂ)
    (hdet : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1) (u v : ℂ × ℂ) (R χ : ℝ) (hR : 0 < R) :
    detSpinor (akcjaSU2 a b u) (akcjaSU2 a b v) = detSpinor u v ∧
    (let u_chi : ℂ × ℂ := ((R * Real.cos (2 * Real.pi * χ) : ℝ), (R * Real.sin (2 * Real.pi * χ) : ℝ))
     let v_chi : ℂ × ℂ := ((R * Real.cos (2 * Real.pi * χ) : ℝ), (-(R * Real.sin (2 * Real.pi * χ)) : ℝ))
     let E_klin : ℝ := -(‖detSpinor u_chi v_chi‖ ^ 2)
     E_klin = -(R ^ 4) * Real.sin (4 * Real.pi * χ) ^ 2 ∧
     -(R ^ 4) ≤ E_klin ∧
     (0 ≤ χ → χ ≤ 1 / 4 → (E_klin = -(R ^ 4) ↔ χ = 1 / 8))) := by
  refine ⟨?_, ?_⟩
  · have hns : Complex.normSq a + Complex.normSq b = 1 := by
      rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
      exact hdet
    have ha_star : a * star a = (Complex.normSq a : ℂ) := by
      simpa [Complex.star_def] using Complex.mul_conj a
    have hb_star : b * star b = (Complex.normSq b : ℂ) := by
      simpa [Complex.star_def] using Complex.mul_conj b
    have hsum1 : a * star a + b * star b = 1 := by
      rw [ha_star, hb_star, ← Complex.ofReal_add, hns, Complex.ofReal_one]
    calc
      detSpinor (akcjaSU2 a b u) (akcjaSU2 a b v)
          = (a * star a + b * star b) * (u.1 * v.2 - u.2 * v.1) := by
        dsimp [detSpinor, akcjaSU2]; ring
      _ = detSpinor u v := by rw [hsum1, one_mul]; rfl
  · dsimp only
    let u_chi : ℂ × ℂ := ((R * Real.cos (2 * Real.pi * χ) : ℝ), (R * Real.sin (2 * Real.pi * χ) : ℝ))
    let v_chi : ℂ × ℂ := ((R * Real.cos (2 * Real.pi * χ) : ℝ), (-(R * Real.sin (2 * Real.pi * χ)) : ℝ))
    have hdet_r :
        (R * Real.cos (2 * Real.pi * χ)) * (-(R * Real.sin (2 * Real.pi * χ))) -
          (R * Real.sin (2 * Real.pi * χ)) * (R * Real.cos (2 * Real.pi * χ)) =
          -(R ^ 2 * Real.sin (4 * Real.pi * χ)) := by
      rw [show 4 * Real.pi * χ = 2 * (2 * Real.pi * χ) by ring, Real.sin_two_mul]
      ring
    have hdet_real :
        detSpinor u_chi v_chi = ((-(R ^ 2 * Real.sin (4 * Real.pi * χ)) : ℝ) : ℂ) := by
      dsimp [detSpinor, u_chi, v_chi]
      exact_mod_cast hdet_r
    have hnorm_eq : -(‖detSpinor u_chi v_chi‖ ^ 2) = -(R ^ 4) * Real.sin (4 * Real.pi * χ) ^ 2 := by
      rw [hdet_real, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      ring
    have hsin_le1 : Real.sin (4 * Real.pi * χ) ^ 2 ≤ 1 := Real.sin_sq_le_one _
    have hmin : -(R ^ 4) ≤ -(‖detSpinor u_chi v_chi‖ ^ 2) := by
      rw [hnorm_eq]
      nlinarith [pow_pos hR 4]
    refine ⟨hnorm_eq, hmin, fun hχ0 hχ14 => ?_⟩
    rw [hnorm_eq]
    have hR4_pos : (0 : ℝ) < R ^ 4 := pow_pos hR 4
    have hsin_eq_iff : -(R ^ 4) * Real.sin (4 * Real.pi * χ) ^ 2 = -(R ^ 4) ↔
        Real.sin (4 * Real.pi * χ) ^ 2 = 1 := by
      constructor
      · intro h; nlinarith
      · intro h; rw [h]; ring
    rw [hsin_eq_iff]
    constructor
    · intro hsq
      have hcos2 : Real.cos (4 * Real.pi * χ) ^ 2 = 0 := by
        linarith [Real.sin_sq_add_cos_sq (4 * Real.pi * χ)]
      have hcos0 : Real.cos (4 * Real.pi * χ) = 0 := sq_eq_zero_iff.mp hcos2
      have hangle_nonneg : 0 ≤ 4 * Real.pi * χ := by positivity
      have hangle_le : 4 * Real.pi * χ ≤ Real.pi := by nlinarith [Real.pi_pos]
      have hmem : 4 * Real.pi * χ ∈ Set.Icc 0 Real.pi := ⟨hangle_nonneg, hangle_le⟩
      have hpi2 : Real.pi / 2 ∈ Set.Icc 0 Real.pi := ⟨by positivity, by linarith [Real.pi_pos]⟩
      have hinj := Real.strictAntiOn_cos.injOn hmem hpi2 (by rw [hcos0, Real.cos_pi_div_two])
      have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
      field_simp [hpi_ne] at hinj ⊢
      linarith
    · rintro rfl
      rw [show 4 * Real.pi * (1 / 8 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two]
      norm_num

/-- **Doprecyzowanie selekcji fizycznej `χ = ⅛` względem kontrmodelu nieliniowego:**
1. Dla dowolnej funkcji energii `f : ℝ → ℝ` ściśle malejącej względem `‖detSpinor‖²` na `[0, R⁴]`
   (atrakcja maksymalnego klina), kompozycja `f ∘ ‖detSpinor‖²` pozostaje niezmiennicza pod `SU(2)`
   i na przedziale `[0, ¼]` osiąga ścisłe jedyne minimum w `χ = ⅛`.
2. Sama niezmienniczość pod `SU(2)` nie wystarcza bez zasady monotoniczności: alternatywna energia
   `(s − ½)²` na tej samej rodzinie znika w `χ = 1/16`, podczas gdy w `χ = ⅛` wynosi `1/4`. -/
theorem zadanie43_su2_monotonicznosc_vs_kontrmodel :
    (∀ (f : ℝ → ℝ) (R : ℝ), 0 < R →
      (∀ x ∈ Set.Icc (0 : ℝ) (R ^ 4), ∀ y ∈ Set.Icc (0 : ℝ) (R ^ 4), x < y → f y < f x) →
      (∀ a b : ℂ, ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1 → ∀ u v : ℂ × ℂ,
        f (‖detSpinor (akcjaSU2 a b u) (akcjaSU2 a b v)‖ ^ 2) = f (‖detSpinor u v‖ ^ 2)) ∧
      (∀ χ : ℝ, 0 ≤ χ → χ ≤ 1 / 4 →
        let u_chi : ℂ × ℂ := ((R * Real.cos (2 * Real.pi * χ) : ℝ), (R * Real.sin (2 * Real.pi * χ) : ℝ))
        let v_chi : ℂ × ℂ := ((R * Real.cos (2 * Real.pi * χ) : ℝ), (-(R * Real.sin (2 * Real.pi * χ)) : ℝ))
        f (R ^ 4) ≤ f (‖detSpinor u_chi v_chi‖ ^ 2) ∧
        (f (‖detSpinor u_chi v_chi‖ ^ 2) = f (R ^ 4) ↔ χ = 1 / 8))) ∧
    ((∀ χ : ℝ, 0 ≤ (Real.sin (4 * Real.pi * χ) ^ 2 - 1 / 2) ^ 2) ∧
     (Real.sin (4 * Real.pi * (1 / 16)) ^ 2 - 1 / 2) ^ 2 = 0 ∧
     (Real.sin (4 * Real.pi * (1 / 8)) ^ 2 - 1 / 2) ^ 2 = 1 / 4) := by
  refine ⟨?_, ?_⟩
  · intro f R hR hf_dec
    refine ⟨fun a b hdet u v => ?_, fun χ h0 h14 => ?_⟩
    · rw [(zadanie43_su2_niezmienniczy_wybor_chi_jedna_osma a b hdet u v R 0 hR).1]
    · dsimp only
      have hcore := (zadanie43_su2_niezmienniczy_wybor_chi_jedna_osma 1 0 (by norm_num) (0, 0) (0, 0) R χ hR).2
      have hEk : -(‖detSpinor
          (((R * Real.cos (2 * Real.pi * χ) : ℝ) : ℂ), ((R * Real.sin (2 * Real.pi * χ) : ℝ) : ℂ))
          (((R * Real.cos (2 * Real.pi * χ) : ℝ) : ℂ), ((-(R * Real.sin (2 * Real.pi * χ)) : ℝ) : ℂ))‖ ^ 2) =
          -(R ^ 4) * Real.sin (4 * Real.pi * χ) ^ 2 := hcore.1
      have hle_R4 :
          ‖detSpinor
            (((R * Real.cos (2 * Real.pi * χ) : ℝ) : ℂ), ((R * Real.sin (2 * Real.pi * χ) : ℝ) : ℂ))
            (((R * Real.cos (2 * Real.pi * χ) : ℝ) : ℂ), ((-(R * Real.sin (2 * Real.pi * χ)) : ℝ) : ℂ))‖ ^ 2 ≤ R ^ 4 := by
        linarith [hcore.2.1, hEk]
      have hmem_s :
          ‖detSpinor
            (((R * Real.cos (2 * Real.pi * χ) : ℝ) : ℂ), ((R * Real.sin (2 * Real.pi * χ) : ℝ) : ℂ))
            (((R * Real.cos (2 * Real.pi * χ) : ℝ) : ℂ), ((-(R * Real.sin (2 * Real.pi * χ)) : ℝ) : ℂ))‖ ^ 2 ∈
            Set.Icc (0 : ℝ) (R ^ 4) := ⟨sq_nonneg _, hle_R4⟩
      have hmem_R4 : R ^ 4 ∈ Set.Icc (0 : ℝ) (R ^ 4) := ⟨by positivity, le_rfl⟩
      have hmin_f :
          f (R ^ 4) ≤ f (‖detSpinor
            (((R * Real.cos (2 * Real.pi * χ) : ℝ) : ℂ), ((R * Real.sin (2 * Real.pi * χ) : ℝ) : ℂ))
            (((R * Real.cos (2 * Real.pi * χ) : ℝ) : ℂ), ((-(R * Real.sin (2 * Real.pi * χ)) : ℝ) : ℂ))‖ ^ 2) := by
        rcases eq_or_lt_of_le hle_R4 with heq | hlt
        · rw [heq]
        · exact (hf_dec _ hmem_s _ hmem_R4 hlt).le
      refine ⟨hmin_f, ?_⟩
      constructor
      · intro heq_f
        have hs_eq_R4 :
            ‖detSpinor
              (((R * Real.cos (2 * Real.pi * χ) : ℝ) : ℂ), ((R * Real.sin (2 * Real.pi * χ) : ℝ) : ℂ))
              (((R * Real.cos (2 * Real.pi * χ) : ℝ) : ℂ), ((-(R * Real.sin (2 * Real.pi * χ)) : ℝ) : ℂ))‖ ^ 2 = R ^ 4 := by
          by_contra hne
          have hlt := lt_of_le_of_ne hle_R4 hne
          exact (ne_of_gt (hf_dec _ hmem_s _ hmem_R4 hlt)) heq_f
        exact (hcore.2.2 h0 h14).mp (by linarith [hcore.1])
      · intro hχ_eq
        have hEk_eq : -(‖detSpinor
            (((R * Real.cos (2 * Real.pi * χ) : ℝ) : ℂ), ((R * Real.sin (2 * Real.pi * χ) : ℝ) : ℂ))
            (((R * Real.cos (2 * Real.pi * χ) : ℝ) : ℂ), ((-(R * Real.sin (2 * Real.pi * χ)) : ℝ) : ℂ))‖ ^ 2) = -(R ^ 4) :=
          (hcore.2.2 h0 h14).mpr hχ_eq
        rw [show ‖detSpinor
            (((R * Real.cos (2 * Real.pi * χ) : ℝ) : ℂ), ((R * Real.sin (2 * Real.pi * χ) : ℝ) : ℂ))
            (((R * Real.cos (2 * Real.pi * χ) : ℝ) : ℂ), ((-(R * Real.sin (2 * Real.pi * χ)) : ℝ) : ℂ))‖ ^ 2 = R ^ 4 by linarith]
  · refine ⟨fun _ => sq_nonneg _, ?_, ?_⟩
    · rw [show 4 * Real.pi * (1 / 16 : ℝ) = Real.pi / 4 by ring, Real.sin_pi_div_four,
        div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    · rw [show 4 * Real.pi * (1 / 8 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two]
      norm_num

/-! ## 3. Wektor Laplace'a–Rungego–Lenza i Algebra Pauliego `SO(4)` Atomu Wodoru -/

/-- Wektor trójwymiarowy `ℝ³`. -/
abbrev Wek3 := ℝ × ℝ × ℝ

/-- Iloczyn skalarny `a · b` w `ℝ³`. -/
def dot3 (a b : Wek3) : ℝ :=
  a.1 * b.1 + a.2.1 * b.2.1 + a.2.2 * b.2.2

/-- Kwadrat normy euklidesowej `‖a‖²` w `ℝ³`. -/
def normKw3 (a : Wek3) : ℝ := dot3 a a

/-- Iloczyn wektorowy `a × b` w `ℝ³`. -/
def cross3 (a b : Wek3) : Wek3 :=
  (a.2.1 * b.2.2 - a.2.2 * b.2.1,
   a.2.2 * b.1 - a.1 * b.2.2,
   a.1 * b.2.1 - a.2.1 * b.1)

/-- Skalowanie wektora `c · a` w `ℝ³`. -/
def smul3 (c : ℝ) (a : Wek3) : Wek3 := (c * a.1, c * a.2.1, c * a.2.2)

/-- Różnica wektorów `a − b` w `ℝ³`. -/
def sub3 (a b : Wek3) : Wek3 := (a.1 - b.1, a.2.1 - b.2.1, a.2.2 - b.2.2)

/-- Suma wektorów `a + b` w `ℝ³`. -/
def add3 (a b : Wek3) : Wek3 := (a.1 + b.1, a.2.1 + b.2.1, a.2.2 + b.2.2)

/-- Orbitalny moment pędu `L = r × p`. -/
def momentPedu (r p : Wek3) : Wek3 := cross3 r p

/-- Całkowita energia w potencjale Coulomba `H = ‖p‖² / (2m) − k / r`. -/
noncomputable def energiaCoulomba (m k rad : ℝ) (p : Wek3) : ℝ :=
  normKw3 p / (2 * m) - k / rad

/-- Wektor Laplace'a–Rungego–Lenza `A = p × (r × p) − (m·k / r) · r`. -/
noncomputable def wektorRungeLenza (m k rad : ℝ) (r p : Wek3) : Wek3 :=
  sub3 (cross3 p (cross3 r p)) (smul3 (m * k / rad) r)

/-- **Tożsamości geometryczne wektora Rungego–Lenza (więz `S³`):**
(1) `L · A = 0` (moment pędu i wektor Rungego–Lenza są prostopadłe — warunek redukcji `SO(4)`),
(2) `‖A‖² = m²k² + 2m E ‖L‖²` (tożsamość Casimira wiążąca energię `E` ze sferą `S³`). -/
theorem rungeLenz_prostopadly_i_kwadrat (m k rad : ℝ) (hm : m ≠ 0) (hrad : rad ≠ 0)
    (r p : Wek3) (hr_norm : normKw3 r = rad ^ 2) :
    dot3 (momentPedu r p) (wektorRungeLenza m k rad r p) = 0 ∧
    normKw3 (wektorRungeLenza m k rad r p) =
      m ^ 2 * k ^ 2 + 2 * m * energiaCoulomba m k rad p * normKw3 (momentPedu r p) := by
  have hlagr : normKw3 (cross3 p (cross3 r p)) = normKw3 p * normKw3 (cross3 r p) := by
    unfold normKw3 dot3 cross3; ring
  have hdotr : dot3 (cross3 p (cross3 r p)) r = normKw3 (cross3 r p) := by
    unfold normKw3 cross3; unfold dot3; ring
  have hsub : ∀ a b : Wek3, normKw3 (sub3 a b) = normKw3 a - 2 * dot3 a b + normKw3 b := by
    intro a b; unfold normKw3 sub3 dot3; ring
  have hsmul_n : ∀ c a, normKw3 (smul3 c a) = c ^ 2 * normKw3 a := by
    intro c a; unfold normKw3 dot3 smul3; ring
  have hsmul_d : ∀ c a b, dot3 a (smul3 c b) = c * dot3 a b := by
    intro c a b; unfold dot3 smul3; ring
  constructor
  · unfold dot3 momentPedu wektorRungeLenza cross3 sub3 smul3; ring
  · unfold wektorRungeLenza momentPedu energiaCoulomba
    rw [hsub, hlagr, hsmul_d, hdotr, hsmul_n, hr_norm]
    field_simp [hm, hrad]
    ring

/-- **Ścisłe zachowanie wektora Rungego–Lenza w polu Coulomba `1/r²`:**
wzdłuż równań ruchu `dr/dt = p/m`, `dp/dt = −(k/r³)r`, `dr/dt_rad = (r·p)/(m·rad)` zarówno
orbitalny moment pędu `L`, jak i cały wektor `A = p × L − (mk/rad)r` mają pochodną równą zero. -/
theorem rungeLenz_zachowany_w_polu_coulomba (m k rad : ℝ) (hm : m ≠ 0) (hrad : rad ≠ 0)
    (r p : Wek3) (hr_norm : normKw3 r = rad ^ 2) :
    let dr : Wek3 := smul3 (1 / m) p
    let dp : Wek3 := smul3 (-k / rad ^ 3) r
    let drad : ℝ := dot3 r p / (m * rad)
    let dL : Wek3 := add3 (cross3 dr p) (cross3 r dp)
    let dA : Wek3 :=
      sub3 (add3 (cross3 dp (cross3 r p)) (cross3 p dL))
           (add3 (smul3 (-(m * k * drad / rad ^ 2)) r) (smul3 (m * k / rad) dr))
    dL = (0, 0, 0) ∧ dA = (0, 0, 0) := by
  dsimp only
  have hdL : add3 (cross3 (smul3 (1 / m) p) p) (cross3 r (smul3 (-k / rad ^ 3) r)) = (0, 0, 0) := by
    unfold add3 cross3 smul3
    ext <;> dsimp only <;> ring
  refine ⟨hdL, ?_⟩
  rw [hdL]
  have hsmul_c : ∀ t : ℝ, ∀ a b : Wek3, cross3 (smul3 t a) b = smul3 t (cross3 a b) := by
    intro t a b; unfold cross3 smul3; ext <;> dsimp only <;> ring
  have hbac : cross3 r (cross3 r p) = sub3 (smul3 (dot3 r p) r) (smul3 (normKw3 r) p) := by
    unfold normKw3
    unfold cross3 sub3 smul3 dot3; ext <;> dsimp only <;> ring
  have hdp :
      cross3 (smul3 (-k / rad ^ 3) r) (cross3 r p) =
        smul3 (-k / rad ^ 3) (sub3 (smul3 (dot3 r p) r) (smul3 (rad ^ 2) p)) := by
    rw [hsmul_c, hbac, hr_norm]
  rw [hdp]
  unfold sub3 add3 cross3 smul3 dot3
  ext <;> dsimp only <;> field_simp [hm, hrad] <;> ring

/-- **Algebra Pauliego `SO(4) ≃ SU(2) ⊕ SU(2)` i widmo wodoru `E_n = −m k² / (2 ħ² n²)`:**
(1) `‖(L + Ã)/2‖² = ‖(L − Ã)/2‖² ↔ L · Ã = 0`,
(2) z kwantowania Casimira `m²k² + 2m E (4ħ² j(j+1) + ħ²) = 0` przy `2j + 1 = n` wynika jednoznacznie
    wzór Bohra–Pauliego na energię `n`-tej powłoki oraz degeneracja orbitalna `n²`. -/
theorem pauli_so4_widmo_wodoru (L A_skal : Wek3) (m k ħ E j : ℝ) (n : ℕ)
    (hm : 0 < m) (_hk : 0 < k) (hħ : 0 < ħ) (hn : 1 ≤ n)
    (hjn : 2 * j + 1 = (n : ℝ))
    (hcasimir : m ^ 2 * k ^ 2 + 2 * m * E * (4 * ħ ^ 2 * j * (j + 1) + ħ ^ 2) = 0) :
    (normKw3 (smul3 (1 / 2) (add3 L A_skal)) = normKw3 (smul3 (1 / 2) (sub3 L A_skal)) ↔
      dot3 L A_skal = 0) ∧
    (normKw3 L + normKw3 A_skal =
      2 * (normKw3 (smul3 (1 / 2) (add3 L A_skal)) + normKw3 (smul3 (1 / 2) (sub3 L A_skal)))) ∧
    (E = -(m * k ^ 2) / (2 * ħ ^ 2 * (n : ℝ) ^ 2) ∧ (2 * j + 1) ^ 2 = (n : ℝ) ^ 2) := by
  have hL_p : normKw3 (smul3 (1 / 2) (add3 L A_skal)) =
      (normKw3 L + 2 * dot3 L A_skal + normKw3 A_skal) / 4 := by
    unfold normKw3 dot3 smul3 add3; ring
  have hL_m : normKw3 (smul3 (1 / 2) (sub3 L A_skal)) =
      (normKw3 L - 2 * dot3 L A_skal + normKw3 A_skal) / 4 := by
    unfold normKw3 dot3 smul3 sub3; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [hL_p, hL_m]
    constructor <;> intro h <;> linarith
  · rw [hL_p, hL_m]
    ring
  · have hdeg : (2 * j + 1) ^ 2 = (n : ℝ) ^ 2 := by rw [hjn]
    have h4j : 4 * ħ ^ 2 * j * (j + 1) + ħ ^ 2 = ħ ^ 2 * (n : ℝ) ^ 2 := by
      calc
        4 * ħ ^ 2 * j * (j + 1) + ħ ^ 2 = ħ ^ 2 * (2 * j + 1) ^ 2 := by ring
        _ = ħ ^ 2 * (n : ℝ) ^ 2 := by rw [hdeg]
    rw [h4j] at hcasimir
    have hm_factor : m * (m * k ^ 2 + 2 * E * ħ ^ 2 * (n : ℝ) ^ 2) = 0 := by
      linarith [hcasimir]
    have hreduced : m * k ^ 2 + 2 * E * ħ ^ 2 * (n : ℝ) ^ 2 = 0 :=
      (mul_eq_zero.mp hm_factor).resolve_left hm.ne'
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    refine ⟨?_, hdeg⟩
    field_simp [hħ.ne', hn_pos.ne']
    linarith


/-! ## 5. Nieprzemienna Płytka Wilsona `SU(2)/SU(3)` oraz Twistory Penrose'a (`ℂ⁴ → ℝ¹'³`) -/

/-- Warunek unitarności macierzy cechowania `G ∈ U(n)` (`SU(2)`, `SU(3)` itd.). -/
def Unitarna {n : ℕ} (G : MacierzC n) : Prop :=
  mulM (dagM G) G = idM n ∧ mulM G (dagM G) = idM n

/-- Lokalna nieprzemienna transformacja połączenia krawędziowego `U'_{x,y} = G_x U_{x,y} G_y†`. -/
def transLink {V : Type*} {n : ℕ} (G : V → MacierzC n) (U : V → V → MacierzC n)
    (x y : V) : MacierzC n :=
  mulM (mulM (G x) (U x y)) (dagM (G y))

/-- Zamknięta pętla płytki Wilsona `U_□(x, y, z, w) = U_{xy} U_{yz} U_{zw} U_{wx}` na sieci. -/
def wilsonPlaquette {V : Type*} {n : ℕ} (U : V → V → MacierzC n) (x y z w : V) : MacierzC n :=
  mulM (mulM (mulM (U x y) (U y z)) (U z w)) (U w x)

/-- **Nieprzemienna kowariancja krawędzi `U(N)` / `SU(2)` / `SU(3)`:**
dla pola materii `Ψ'(x) = G_x Ψ(x)` i transformowanych linków `U'_{x,y} = G_x U_{x,y} G_y†`
różnica kowariantna obraca się przez `G_x`, a jej energia krawędzi pozostaje dokładnie niezmiennicza. -/
theorem kowRoznicaNieprzemienna_cechowanie {V : Type*} {n : ℕ}
    (G : V → MacierzC n) (hG : ∀ v, Unitarna (G v))
    (Ψ : V → Fin n → ℂ) (U : V → V → MacierzC n) (x y : V) :
    let Ψ' : V → Fin n → ℂ := fun v => wektorDzialaj (G v) (Ψ v)
    let U' : V → V → MacierzC n := transLink G U
    let D : Fin n → ℂ := fun i => Ψ x i - wektorDzialaj (U x y) (Ψ y) i
    let D' : Fin n → ℂ := fun i => Ψ' x i - wektorDzialaj (U' x y) (Ψ' y) i
    D' = wektorDzialaj (G x) D ∧
    (∑ i : Fin n, ‖D' i‖ ^ 2) = ∑ i : Fin n, ‖D i‖ ^ 2 := by
  dsimp only
  have hUx : wektorDzialaj (transLink G U x y) (wektorDzialaj (G y) (Ψ y)) =
      wektorDzialaj (G x) (wektorDzialaj (U x y) (Ψ y)) := by
    unfold transLink
    rw [← wektorDzialaj_mul, mulM_assoc, mulM_assoc, (hG y).1, mulM_id_right, wektorDzialaj_mul]
  have hcov :
      (fun i => wektorDzialaj (G x) (Ψ x) i -
          wektorDzialaj (transLink G U x y) (wektorDzialaj (G y) (Ψ y)) i) =
        wektorDzialaj (G x) (fun i => Ψ x i - wektorDzialaj (U x y) (Ψ y) i) := by
    rw [hUx]
    funext i
    dsimp [wektorDzialaj]
    simp only [mul_sub, Finset.sum_sub_distrib]
  refine ⟨hcov, ?_⟩
  let w : Fin n → ℂ := fun i => Ψ x i - wektorDzialaj (U x y) (Ψ y) i
  have hw_eq :
      ∀ i, wektorDzialaj (G x) (Ψ x) i -
          wektorDzialaj (transLink G U x y) (wektorDzialaj (G y) (Ψ y)) i =
        wektorDzialaj (G x) w i := fun i => congrFun hcov i
  simp_rw [hw_eq]
  have hc :
      ((∑ i : Fin n, ‖wektorDzialaj (G x) w i‖ ^ 2 : ℝ) : ℂ) =
        ((∑ i : Fin n, ‖w i‖ ^ 2 : ℝ) : ℂ) := by
    rw [← iloczynSkalarnyC_self, ← iloczynSkalarnyC_adjoint, ← wektorDzialaj_mul,
      (hG x).1, wektorDzialaj_id, iloczynSkalarnyC_self]
  exact_mod_cast hc

/-- **Niezmienniczość nieprzemiennej płytki Wilsona (`SU(2)` i `SU(3)` na kracie):**
pętla płytki transformuje się kowariantnie `W'_□ = G_x W_□ G_x†`, a jej ślad `Tr(W_□)`
(działanie Yanga–Millsa–Wilsona na sieci) jest ściśle niezmienniczy względem lokalnych macierzy `U(n)`. -/
theorem wilsonPlaquette_slad_niezmienniczy {V : Type*} {n : ℕ}
    (G : V → MacierzC n) (hG : ∀ v, Unitarna (G v))
    (U : V → V → MacierzC n) (x y z w : V) :
    wilsonPlaquette (transLink G U) x y z w =
      mulM (mulM (G x) (wilsonPlaquette U x y z w)) (dagM (G x)) ∧
    trM (wilsonPlaquette (transLink G U) x y z w) = trM (wilsonPlaquette U x y z w) := by
  have hc12 :
      mulM (transLink G U x y) (transLink G U y z) =
        mulM (mulM (G x) (mulM (U x y) (U y z))) (dagM (G z)) := by
    unfold transLink
    calc
      mulM (mulM (mulM (G x) (U x y)) (dagM (G y))) (mulM (mulM (G y) (U y z)) (dagM (G z)))
          = mulM (mulM (G x) (U x y))
              (mulM (mulM (dagM (G y)) (G y)) (mulM (U y z) (dagM (G z)))) := by
        simp only [mulM_assoc]
      _ = mulM (mulM (G x) (U x y)) (mulM (U y z) (dagM (G z))) := by
        rw [(hG y).1, mulM_id_left]
      _ = mulM (mulM (G x) (mulM (U x y) (U y z))) (dagM (G z)) := by
        simp only [mulM_assoc]
  have hc123 :
      mulM (mulM (transLink G U x y) (transLink G U y z)) (transLink G U z w) =
        mulM (mulM (G x) (mulM (mulM (U x y) (U y z)) (U z w))) (dagM (G w)) := by
    rw [hc12]
    unfold transLink
    calc
      mulM (mulM (mulM (G x) (mulM (U x y) (U y z))) (dagM (G z)))
          (mulM (mulM (G z) (U z w)) (dagM (G w)))
          = mulM (mulM (G x) (mulM (U x y) (U y z)))
              (mulM (mulM (dagM (G z)) (G z)) (mulM (U z w) (dagM (G w)))) := by
        simp only [mulM_assoc]
      _ = mulM (mulM (G x) (mulM (U x y) (U y z))) (mulM (U z w) (dagM (G w))) := by
        rw [(hG z).1, mulM_id_left]
      _ = mulM (mulM (G x) (mulM (mulM (U x y) (U y z)) (U z w))) (dagM (G w)) := by
        simp only [mulM_assoc]
  have hplaq :
      wilsonPlaquette (transLink G U) x y z w =
        mulM (mulM (G x) (wilsonPlaquette U x y z w)) (dagM (G x)) := by
    unfold wilsonPlaquette
    rw [hc123]
    conv_lhs => rhs; unfold transLink
    calc
      mulM (mulM (mulM (G x) (mulM (mulM (U x y) (U y z)) (U z w))) (dagM (G w)))
          (mulM (mulM (G w) (U w x)) (dagM (G x)))
          = mulM (mulM (G x) (mulM (mulM (U x y) (U y z)) (U z w)))
              (mulM (mulM (dagM (G w)) (G w)) (mulM (U w x) (dagM (G x)))) := by
        simp only [mulM_assoc]
      _ = mulM (mulM (G x) (mulM (mulM (U x y) (U y z)) (U z w))) (mulM (U w x) (dagM (G x))) := by
        rw [(hG w).1, mulM_id_left]
      _ = mulM (mulM (G x) (mulM (mulM (mulM (U x y) (U y z)) (U z w)) (U w x))) (dagM (G x)) := by
        simp only [mulM_assoc]
  refine ⟨hplaq, ?_⟩
  rw [hplaq, trM_mul_comm, ← mulM_assoc, (hG x).1, mulM_id_left]

/-- Równanie incydencji Penrose'a `ω^A = i X^{AA'} π_{A'}` dla punktu czasoprzestrzeni
`X = (t, x, y, z) ∈ ℝ⁴` i spinora `π = (π₀, π₁) ∈ ℂ²`. -/
def incydencjaTwistor (X : ℝ × ℝ × ℝ × ℝ) (pi_sp : ℂ × ℂ) : ℂ × ℂ :=
  let (t, x, y, z) := X
  (Complex.I * (((t + z : ℝ) : ℂ) * pi_sp.1 + ((x : ℂ) - Complex.I * (y : ℂ)) * pi_sp.2),
   Complex.I * (((x : ℂ) + Complex.I * (y : ℂ)) * pi_sp.1 + ((t - z : ℝ) : ℂ) * pi_sp.2))

/-- Zerowy promień światła (kierunek Hopfa twistora) stowarzyszony ze spinorem `π ∈ ℂ²`. -/
noncomputable def promienHopfaTwistor (pi_sp : ℂ × ℂ) : ℝ × ℝ × ℝ × ℝ :=
  (Complex.normSq pi_sp.1 + Complex.normSq pi_sp.2,
   -(2 * (pi_sp.1 * star pi_sp.2).re),
   2 * (pi_sp.1 * star pi_sp.2).im,
   Complex.normSq pi_sp.2 - Complex.normSq pi_sp.1)

/-- **Twistor Penrose'a — zerowa helikalność:** dla każdego punktu rzeczywistego `X ∈ ℝ¹'³`
równanie incydencji Penrose'a `ω = i X π` automatycznie daje zerową helikalność
`h = Re(ω₀ π₀* + ω₁ π₁*) = 0`. -/
theorem twistor_incydencja_zerowa_helikalnosc (X : ℝ × ℝ × ℝ × ℝ) (pi_sp : ℂ × ℂ) :
    let ω := incydencjaTwistor X pi_sp
    (ω.1 * star pi_sp.1 + ω.2 * star pi_sp.2).re = 0 := by
  rcases X with ⟨t, x, y, z⟩
  rcases pi_sp with ⟨p1, p2⟩
  dsimp [incydencjaTwistor]
  simp only [add_re, add_im, sub_re, sub_im, mul_re, mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
  ring

/-- **Twistor Penrose'a — geodezyjna zerowa z rzutu Hopfa:**
kierunek `k = promienHopfaTwistor π` jest zawsze wektorem zerowym stożka światła
(`k₀² − k₁² − k₂² − k₃² = 0`), ma dodatnią energię dla `π ≠ 0` i jest dokładną linią
niezmienniczą równania incydencji `incydencjaTwistor (X + τ·k) π = incydencjaTwistor X π`. -/
theorem twistor_incydencja_promien_hopfa (X : ℝ × ℝ × ℝ × ℝ) (pi_sp : ℂ × ℂ) (τ : ℝ) :
    let k := promienHopfaTwistor pi_sp
    k.1 ^ 2 - k.2.1 ^ 2 - k.2.2.1 ^ 2 - k.2.2.2 ^ 2 = 0 ∧
    (pi_sp ≠ (0, 0) → 0 < k.1) ∧
    incydencjaTwistor (X.1 + τ * k.1, X.2.1 + τ * k.2.1, X.2.2.1 + τ * k.2.2.1, X.2.2.2 + τ * k.2.2.2)
      pi_sp = incydencjaTwistor X pi_sp := by
  rcases X with ⟨t, x, y, z⟩
  rcases pi_sp with ⟨p1, p2⟩
  dsimp [promienHopfaTwistor]
  refine ⟨?_, ?_, ?_⟩
  · simp only [Complex.normSq_apply, mul_re, mul_im, Complex.conj_re, Complex.conj_im]
    ring
  · intro hne
    by_contra hle
    have hns1 : 0 ≤ Complex.normSq p1 := Complex.normSq_nonneg p1
    have hns2 : 0 ≤ Complex.normSq p2 := Complex.normSq_nonneg p2
    have h01 : Complex.normSq p1 = 0 := by linarith
    have h02 : Complex.normSq p2 = 0 := by linarith
    rw [Complex.normSq_eq_zero] at h01 h02
    exact hne (by rw [h01, h02])
  · unfold incydencjaTwistor
    apply Prod.ext <;> apply Complex.ext <;> dsimp only <;>
      simp [Complex.normSq_apply] <;>
      ring

end LekcjaModulo.FizykaNoweMosty
