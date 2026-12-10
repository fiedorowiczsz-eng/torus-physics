/-
Copyright (c) 2026 Szymon Fiedorowicz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Szymon Fiedorowicz
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic
import LekcjaModulo.SilnikFizyczny
import LekcjaModulo.GrafPokrycWynikan
import TorusPhysics.Branch3_EmergentPhysics.MatrixHilbertAndTsirelson
import TorusPhysics.Branch3_EmergentPhysics.EquatorSU2CoulombAndTwistors
import TorusPhysics.Branch3_EmergentPhysics.ClockGravityPPNAndShadow

/-!
# Branch III — Hurwitz 1,2,4,8 vs 16D, SU(3) C_F = 4/3, PPN Throat/GW & D-Dim Derrick–Skyrme

Wave 2.0 modular proof unit (extracted from `LekcjaModulo.FizykaStaleZjawiska`).
Proves Hurwitz–Cayley–Dickson vs 16D sedenions, `SU(3)` Gell-Mann `C_F = 4/3`, throat `b/R = 2`,
`16/15` deflection, `d = 3 ↔ 2` TT GW modes, and `D`-dim `HasDerivAt` Derrick + 3-term Skyrme (`Goal_27`).
-/

set_option autoImplicit false

namespace LekcjaModulo.FizykaStaleZjawiska

open Complex Real Finset
open LekcjaModulo.FizykaNoweMosty

/-! ## 6. Hurwitz `{1,2,4,8}` vs Sedeniony `16`, Gell-Mann `SU(3)` (`C_F = 4/3`) i Testy PPN + Gardziel + Lensing -/

/-- Rekurencyjna wieża Cayleya–Dicksona nad `ℝ`: `CD 0 = ℝ`, `CD 1 = ℂ`, `CD 2 = ℍ`, `CD 3 = 𝕆`, `CD 4 = 𝕊`. -/
abbrev CD : ℕ → Type
  | 0 => ℝ
  | k + 1 => CD k × CD k

/-- Mnożenie z przeciwnym znakiem w wieży Cayleya–Dicksona. -/
def cdNeg : {k : ℕ} → CD k → CD k
  | 0, x => -x
  | _ + 1, (a, b) => (cdNeg a, cdNeg b)

/-- Dodawanie w wieży Cayleya–Dicksona. -/
def cdAdd : {k : ℕ} → CD k → CD k → CD k
  | 0, x, y => x + y
  | _ + 1, (a, b), (c, d) => (cdAdd a c, cdAdd b d)

/-- Odejmowanie w wieży Cayleya–Dicksona. -/
def cdSub : {k : ℕ} → CD k → CD k → CD k
  | 0, x, y => x - y
  | _ + 1, (a, b), (c, d) => (cdSub a c, cdSub b d)

/-- Sprzężenie w wieży Cayleya–Dicksona. -/
def cdConj : {k : ℕ} → CD k → CD k
  | 0, x => x
  | _ + 1, (a, b) => (cdConj a, cdNeg b)

/-- Mnożenie Cayleya–Dicksona `(a, b)(c, d) = (a c − d* b, d a + b c*)`. -/
def cdMul : {k : ℕ} → CD k → CD k → CD k
  | 0, x, y => x * y
  | _ + 1, (a, b), (c, d) =>
      (cdSub (cdMul a c) (cdMul (cdConj d) b), cdAdd (cdMul d a) (cdMul b (cdConj c)))

/-- Kwadrat normy euklidesowej w `CD k`. -/
def cdNormSq : {k : ℕ} → CD k → ℝ
  | 0, x => x ^ 2
  | _ + 1, (a, b) => cdNormSq a + cdNormSq b

/-- Zero w `CD k`. -/
def cdZero : (k : ℕ) → CD k
  | 0 => (0 : ℝ)
  | k + 1 => (cdZero k, cdZero k)

/-- **Twierdzenie o wieży Hurwitza–Cayleya–Dicksona (`1, 2, 4, 8` vs `16`) i swobodzie asymptotycznej QCD:**
norma jest multiplikatywna dla wymiarów `1, 2, 4, 8` (w tym tożsamość 8 kwadratów Degena–Gravesa w `𝕆`),
wymiar czasoprzestrzeni `(d + 1) + 1 = 4` wybiera dokładnie `d = 2` (`ℂ`), sedeniony `d = 16` rozpadają się
jawnym dzielnikiem zera `(e₁ + e₁₀)(e₄ − e₁₅) = 0`, a jednopętlowa funkcja beta `SU(3)` daje `β₀ = 7 > 0`
przy `n_f = 6` oraz próg `n_f ≤ 16`. -/
theorem hurwitz_kompozycja_i_dzielniki_zera_16d :
    (∀ x y : CD 0, cdNormSq (cdMul x y) = cdNormSq x * cdNormSq y) ∧
    (∀ x y : CD 1, cdNormSq (cdMul x y) = cdNormSq x * cdNormSq y) ∧
    (∀ x y : CD 2, cdNormSq (cdMul x y) = cdNormSq x * cdNormSq y) ∧
    (∀ x y : CD 3, cdNormSq (cdMul x y) = cdNormSq x * cdNormSq y) ∧
    (∃ u v : CD 4, cdNormSq u = 2 ∧ cdNormSq v = 2 ∧ cdMul u v = cdZero 4) ∧
    (∀ d : ℕ, (d + 1) + 1 = 4 ↔ d = 2) ∧
    (∀ nf : ℕ, 2 * nf < 11 * 3 ↔ nf ≤ 16) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, fun d => by omega, fun nf => by omega⟩
  · intro x y; simp only [cdNormSq, cdMul]; ring
  · rintro ⟨a, b⟩ ⟨c, d⟩; simp only [cdNormSq, cdMul, cdConj, cdAdd, cdSub]; ring
  · rintro ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩ ⟨⟨c1, c2⟩, ⟨d1, d2⟩⟩
    simp only [cdNormSq, cdMul, cdConj, cdNeg, cdAdd, cdSub]; ring
  · rintro ⟨⟨⟨a0, a1⟩, ⟨a2, a3⟩⟩, ⟨⟨a4, a5⟩, ⟨a6, a7⟩⟩⟩
      ⟨⟨⟨c0, c1⟩, ⟨c2, c3⟩⟩, ⟨⟨c4, c5⟩, ⟨c6, c7⟩⟩⟩
    simp only [cdNormSq, cdMul, cdConj, cdNeg, cdAdd, cdSub]; ring
  · let u : CD 4 :=
      ((((0, 1), (0, 0)), ((0, 0), (0, 0))), (((0, 0), (1, 0)), ((0, 0), (0, 0))))
    let v : CD 4 :=
      ((((0, 0), (0, 0)), ((1, 0), (0, 0))), (((0, 0), (0, 0)), ((0, 0), (0, -1))))
    refine ⟨u, v, ?_, ?_, ?_⟩
    · simp only [u, cdNormSq]; norm_num
    · simp only [v, cdNormSq]; norm_num
    · simp only [u, v, cdMul, cdConj, cdNeg, cdAdd, cdSub, cdZero]; norm_num

/-- Osiem generatorów Gell-Manna `λ₁ .. λ₈` grupy `SU(3)` jako macierze `MacierzC 3`. -/
noncomputable def gellMann (a : Fin 8) : MacierzC 3 := fun i j =>
  match a.val, i.val, j.val with
  | 0, 0, 1 => 1 | 0, 1, 0 => 1
  | 1, 0, 1 => -Complex.I | 1, 1, 0 => Complex.I
  | 2, 0, 0 => 1 | 2, 1, 1 => -1
  | 3, 0, 2 => 1 | 3, 2, 0 => 1
  | 4, 0, 2 => -Complex.I | 4, 2, 0 => Complex.I
  | 5, 1, 2 => 1 | 5, 2, 1 => 1
  | 6, 1, 2 => -Complex.I | 6, 2, 1 => Complex.I
  | 7, 0, 0 => ((1 / Real.sqrt 3 : ℝ) : ℂ)
  | 7, 1, 1 => ((1 / Real.sqrt 3 : ℝ) : ℂ)
  | 7, 2, 2 => ((-2 / Real.sqrt 3 : ℝ) : ℂ)
  | _, _, _ => 0

private lemma gellMann_dag_tr :
    (∀ a : Fin 8, dagM (gellMann a) = gellMann a ∧ trM (gellMann a) = 0) := by
  intro a
  refine ⟨?_, ?_⟩
  · funext i j
    fin_cases a <;> fin_cases i <;> fin_cases j <;>
      simp [dagM, gellMann, Complex.conj_ofReal]
  · fin_cases a <;> (dsimp [trM, gellMann]; rw [Fin.sum_univ_three]; simp; try ring)

private lemma gellMann_ortho :
    ∀ a b : Fin 8, trM (mulM (gellMann a) (gellMann b)) = if a = b then 2 else 0 := by
  have hs3_sq : (Real.sqrt 3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3_inv : ((1 / Real.sqrt 3 : ℝ) : ℂ) = (Real.sqrt 3 : ℂ)⁻¹ := by push_cast; ring
  have hs3_neg : ((-2 / Real.sqrt 3 : ℝ) : ℂ) = -2 * (Real.sqrt 3 : ℂ)⁻¹ := by push_cast; ring
  have hs3_sq_inv : ((Real.sqrt 3 : ℂ)⁻¹) ^ 2 = 1 / 3 := by
    rw [inv_pow, ← Complex.ofReal_pow, hs3_sq]; norm_num
  intro a b
  dsimp [trM, mulM]
  simp only [Fin.sum_univ_three]
  fin_cases a <;> fin_cases b <;>
    (simp [gellMann, hs3_inv, hs3_neg]
     try ring_nf
     try simp only [Complex.I_sq, hs3_sq_inv]
     try ring)

private lemma gellMann_casimir :
    (fun i j : Fin 3 =>
        ∑ a : Fin 8, mulM (smulM (1 / 2) (gellMann a)) (smulM (1 / 2) (gellMann a)) i j) =
      smulM (4 / 3 : ℂ) (idM 3) := by
  have hs3_sq : (Real.sqrt 3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3_inv : ((1 / Real.sqrt 3 : ℝ) : ℂ) = (Real.sqrt 3 : ℂ)⁻¹ := by push_cast; ring
  have hs3_neg : ((-2 / Real.sqrt 3 : ℝ) : ℂ) = -2 * (Real.sqrt 3 : ℂ)⁻¹ := by push_cast; ring
  have hs3_sq_inv : ((Real.sqrt 3 : ℂ)⁻¹) ^ 2 = 1 / 3 := by
    rw [inv_pow, ← Complex.ofReal_pow, hs3_sq]; norm_num
  funext i j
  rw [Fin.sum_univ_eight]
  dsimp [mulM, smulM, idM]
  simp only [Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;>
    (simp [gellMann, hs3_inv, hs3_neg]
     try ring_nf
     try simp only [Complex.I_sq, hs3_sq_inv]
     try ring)

/-- **Algebra kolorowa `SU(3)` i Casimir fundamentalny `C_F = 4/3`:**
wszystkie 8 macierzy Gell-Manna jest hermitowskich i bezśladowych, spełniają ortogonalność
`Tr(λ_a λ_b) = 2 δ_{ab}`, a ich kwadratowy Casimir wynosi dokładnie `C_F = 4/3`
(wobec `C_A = 3`, stąd stosunek siły gluon-kwark `C_A / C_F = 9/4`). -/
theorem su3_gell_mann_casimir_cztery_trzecie :
    (∀ a : Fin 8, dagM (gellMann a) = gellMann a ∧ trM (gellMann a) = 0) ∧
    (∀ a b : Fin 8, trM (mulM (gellMann a) (gellMann b)) = if a = b then 2 else 0) ∧
    (fun i j : Fin 3 =>
        ∑ a : Fin 8, mulM (smulM (1 / 2) (gellMann a)) (smulM (1 / 2) (gellMann a)) i j) =
      smulM (4 / 3 : ℂ) (idM 3) ∧
    ((3 : ℚ) / (4 / 3 : ℚ) = 9 / 4) :=
  ⟨gellMann_dag_tr, gellMann_ortho, gellMann_casimir, by norm_num⟩

/-- Współczynnik PPN ugięcia światła i opóźnienia Shapiro `(α + γ) / 2`. -/
noncomputable def wspUgieciaIShapiroPPN (α_ppn γ_ppn : ℝ) : ℝ := (α_ppn + γ_ppn) / 2

/-- Współczynnik PPN precesji peryhelium Merkurego `(2α + 2γ − β) / 3`. -/
noncomputable def wspPrecesjiPeryheliumPPN (α_ppn β_ppn γ_ppn : ℝ) : ℝ :=
  (2 * α_ppn + 2 * γ_ppn - β_ppn) / 3

/-- Parametr Nordtvedta łamania silnej zasady równoważności `η_N = 4β − γ − 3α`. -/
def parametrNordtvedtaPPN (α_ppn β_ppn γ_ppn : ℝ) : ℝ := 4 * β_ppn - γ_ppn - 3 * α_ppn

/-- **Obserwable PPN, gardziel wormhole'a `b_min / R_gardziel = 2`, ugięcie 2. rzędu `16/15` oraz `2` polaryzacje `h_ij^TT`:**
1. Z predykatu `DopasowaniePPNMetrykiZegarowej α β γ` wynikają klasyczne wskaźniki Einsteina
   (`Eddington = 2× Newton`, `Shapiro = 1`, `Merkury = 1`) oraz dokładnie zerowy efekt Nordtvedta `η_N = 0`.
2. Fizyczny promień powierzchniowy `r · exp(rs/(2r))` osiąga minimum `R_gardziel = (e/2) rs` w `r = rs/2`,
   dając dokładny całkowity stosunek cienia do gardzieli `b_min / R_gardziel = 2`.
3. Stosunek współczynnika ugięcia światła 2. rzędu wynosi `(4π) / (15π/4) = 16/15`.
4. Liczba poprzecznych bezśladowych polaryzacji tensora symetrycznego w `d` wymiarach przestrzennych
   wynosi `2` wyłącznie dla `d = 3` (`3+1D`). -/
theorem metryka_zegarowa_obserwable_ppn_gardziel_i_ugiecie2
    (α_ppn β_ppn γ_ppn rs r : ℝ) (hrs : 0 < rs) (hr : 0 < r)
    (hdop : DopasowaniePPNMetrykiZegarowej α_ppn β_ppn γ_ppn) :
    wspUgieciaIShapiroPPN α_ppn γ_ppn = 1 ∧
    wspUgieciaIShapiroPPN α_ppn γ_ppn = 2 * wspUgieciaIShapiroPPN 1 0 ∧
    wspPrecesjiPeryheliumPPN α_ppn β_ppn γ_ppn = 1 ∧
    parametrNordtvedtaPPN α_ppn β_ppn γ_ppn = 0 ∧
    ((Real.exp 1 / 2) * rs ≤ r * Real.exp (rs / (2 * r)) ∧
      (r * Real.exp (rs / (2 * r)) = (Real.exp 1 / 2) * rs ↔ r = rs / 2)) ∧
    ((Real.exp 1 * rs) / ((Real.exp 1 / 2) * rs) = 2) ∧
    ((4 * Real.pi) / (15 * Real.pi / 4) = 16 / 15) ∧
    (∀ d : ℕ, 2 ≤ d → (d * (d + 1) / 2 - d - 1 = 2 ↔ d = 3)) := by
  have ⟨hα, hβ, hγ⟩ := metryka_zegarowa_ppn_istnienie_i_jedynosc.2.1 α_ppn β_ppn γ_ppn hdop
  have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hrs_ne : rs ≠ 0 := hrs.ne'
  have harea : (Real.exp 1 / 2) * rs ≤ r * Real.exp (rs / (2 * r)) ∧
      (r * Real.exp (rs / (2 * r)) = (Real.exp 1 / 2) * rs ↔ r = rs / 2) := by
    have hr2 : 0 < 2 * r := by linarith
    have hexp_ge : 1 + (rs / (2 * r) - 1) ≤ Real.exp (rs / (2 * r) - 1) := by
      linarith [Real.add_one_le_exp (rs / (2 * r) - 1)]
    have hrew : Real.exp (rs / (2 * r)) = Real.exp 1 * Real.exp (rs / (2 * r) - 1) := by
      rw [← Real.exp_add]; congr 1; ring
    have hepos : 0 < Real.exp 1 := Real.exp_pos 1
    have hle : (Real.exp 1 / 2) * rs ≤ r * Real.exp (rs / (2 * r)) := by
      rw [hrew]
      have h1 : Real.exp 1 * (rs / (2 * r)) ≤ Real.exp 1 * Real.exp (rs / (2 * r) - 1) :=
        mul_le_mul_of_nonneg_left (by linarith) hepos.le
      calc (Real.exp 1 / 2) * rs = r * (Real.exp 1 * (rs / (2 * r))) := by field_simp [hr.ne']
        _ ≤ r * (Real.exp 1 * Real.exp (rs / (2 * r) - 1)) := mul_le_mul_of_nonneg_left h1 hr.le
    refine ⟨hle, ?_⟩
    constructor
    · intro heq
      by_contra hne
      have harg_ne : rs / (2 * r) - 1 ≠ 0 := by
        intro hz
        have h1 : rs / (2 * r) = 1 := by linarith
        have := (div_eq_one_iff_eq hr2.ne').mp h1
        exact hne (by linarith)
      have hstrict : rs / (2 * r) < Real.exp (rs / (2 * r) - 1) := by
        linarith [Real.add_one_lt_exp harg_ne]
      have hlt : (Real.exp 1 / 2) * rs < r * Real.exp (rs / (2 * r)) := by
        rw [hrew]
        have h1 : Real.exp 1 * (rs / (2 * r)) < Real.exp 1 * Real.exp (rs / (2 * r) - 1) :=
          mul_lt_mul_of_pos_left hstrict hepos
        calc (Real.exp 1 / 2) * rs = r * (Real.exp 1 * (rs / (2 * r))) := by field_simp [hr.ne']
          _ < r * (Real.exp 1 * Real.exp (rs / (2 * r) - 1)) := mul_lt_mul_of_pos_left h1 hr
      linarith
    · rintro rfl
      rw [show rs / (2 * (rs / 2)) = 1 by field_simp [hrs_ne]]
      ring
  refine ⟨?_, ?_, ?_, ?_, harea, ?_, ?_, ?_⟩
  · unfold wspUgieciaIShapiroPPN; rw [hα, hγ]; norm_num
  · unfold wspUgieciaIShapiroPPN; rw [hα, hγ]; norm_num
  · unfold wspPrecesjiPeryheliumPPN; rw [hα, hβ, hγ]; norm_num
  · unfold parametrNordtvedtaPPN; rw [hα, hβ, hγ]; norm_num
  · field_simp [hrs_ne, (Real.exp_pos 1).ne']
  · field_simp [hpi_ne]; ring
  · intro d hd2
    constructor
    · intro hdof
      by_cases h4 : d ≤ 5
      · interval_cases d <;> norm_num at hdof <;> rfl
      · have hgt : 6 ≤ d := by omega
        have hlt_sq : (d + 4) * 2 ≤ d * (d + 1) := by
          have h1 : (d + 4) * 2 ≤ d * 6 := by omega
          have h2 : d * 6 ≤ d * (d + 1) := Nat.mul_le_mul_left d (by omega)
          exact le_trans h1 h2
        have hdiv : d + 4 ≤ d * (d + 1) / 2 := (Nat.le_div_iff_mul_le (by norm_num)).mpr hlt_sq
        omega
    · rintro rfl; norm_num

/-- **Macierzowa charakteryzacja 2 polaryzacji poprzecznych bezśladowych (`TT`) w `3+1D`:**
symetryczny tensor zaburzenia `h : Fin 3 → Fin 3 → ℝ` propagujący wzdłuż osi `e₂` (`h i 2 = 0`)
i bezśladowy (`h 0 0 + h 1 1 + h 2 2 = 0`) jest jednoznacznie wyznaczony przez dokładnie dwie
niezależne amplitudy polaryzacji `(h₊, h_×) = (h 0 0, h 0 1)` (`h 1 1 = -h 0 0`, `h 1 0 = h 0 1`)
o kwadracie normy Frobeniusa `∑ i, ∑ j, (h i j)² = 2 * ((h 0 0)² + (h 0 1)²)`. -/
theorem fale_grawitacyjne_3d_dokladnie_dwie_polaryzacje_tt
    (h : Fin 3 → Fin 3 → ℝ)
    (hsym : ∀ i j : Fin 3, h i j = h j i)
    (htrans : ∀ i : Fin 3, h i 2 = 0)
    (htrace : h 0 0 + h 1 1 + h 2 2 = 0) :
    h 1 1 = -h 0 0 ∧
    h 1 0 = h 0 1 ∧
    (∀ j : Fin 3, h 2 j = 0) ∧
    (∑ i : Fin 3, ∑ j : Fin 3, (h i j) ^ 2) = 2 * ((h 0 0) ^ 2 + (h 0 1) ^ 2) := by
  have h22 : h 2 2 = 0 := htrans 2
  have h11 : h 1 1 = -h 0 0 := by linarith
  have h10 : h 1 0 = h 0 1 := hsym 1 0
  have h2j : ∀ j : Fin 3, h 2 j = 0 := fun j => (hsym 2 j).trans (htrans j)
  have h02 : h 0 2 = 0 := htrans 0
  have h12 : h 1 2 = 0 := htrans 1
  have h20 : h 2 0 = 0 := h2j 0
  have h21 : h 2 1 = 0 := h2j 1
  refine ⟨h11, h10, h2j, ?_⟩
  simp only [Fin.sum_univ_three]
  rw [h02, h12, h20, h21, h22, h11, h10]
  ring

/-- **Twierdzenie Derricka w wymiarze `D` oraz pełna stabilizacja 3-członowa Skyrme'a z potencjałem:**
(1) Dla `D = 1` kinki/solitony ciemne (`E₁(R) = E₂/R + R·E₀`) mają gładkie minimum bez członu 4. rzędu;
(2) Dla każdego `D ≥ 3` pochodna skalowania `d/dλ (λ^(D−2) E₂ + λ^D E₀)` jest ściśle dodatnia dla każdego `λ > 0` (zero stanów stacjonarnych w 3D/ND bez stabilizacji);
(3) Pełny 3-członowy model 3D Faddeeva–Skyrme'a z potencjałem (`E(λ) = λ E₂ + E₄/λ + λ³ E₀`) ma ścisłe minimum globalne przy `R = 1` dokładnie dla `E₄ = E₂ + 3 E₀`. -/
theorem derrick_wymiar_d_rachunek_i_pelny_skyrme_potencjal :
    (∀ E2 E0 R : ℝ, 0 < E2 → 0 < E0 → 0 < R →
      2 * Real.sqrt (E2 * E0) ≤ E2 / R + R * E0 ∧
      (E2 / R + R * E0 = 2 * Real.sqrt (E2 * E0) ↔ R = Real.sqrt (E2 / E0))) ∧
    (∀ D : ℕ, 3 ≤ D → ∀ E2 E0 R : ℝ, 0 < E2 → 0 ≤ E0 → 0 < R →
      HasDerivAt (fun r : ℝ => r ^ (D - 2) * E2 + r ^ D * E0)
        (((D - 2 : ℕ) : ℝ) * R ^ (D - 3) * E2 + (D : ℝ) * R ^ (D - 1) * E0) R ∧
      0 < ((D - 2 : ℕ) : ℝ) * R ^ (D - 3) * E2 + (D : ℝ) * R ^ (D - 1) * E0) ∧
    (∀ E2 E4 E0 R : ℝ, 0 < E2 → 0 ≤ E0 → 0 < R →
      HasDerivAt (fun r : ℝ => r * E2 + E4 / r + r ^ 3 * E0)
        (E2 - E4 / R ^ 2 + 3 * R ^ 2 * E0) R ∧
      (E2 - E4 / (1 : ℝ) ^ 2 + 3 * (1 : ℝ) ^ 2 * E0 = 0 ↔ E4 = E2 + 3 * E0) ∧
      (R * E2 + (E2 + 3 * E0) / R + R ^ 3 * E0 - (2 * E2 + 4 * E0) =
          ((R - 1) ^ 2 / R) * (E2 + E0 * ((R + 1) ^ 2 + 2)) ∧
        2 * E2 + 4 * E0 ≤ R * E2 + (E2 + 3 * E0) / R + R ^ 3 * E0 ∧
        (R * E2 + (E2 + 3 * E0) / R + R ^ 3 * E0 = 2 * E2 + 4 * E0 ↔ R = 1))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro E2 E0 R hE2 hE0 hR
    have hsq2 : Real.sqrt E2 ^ 2 = E2 := Real.sq_sqrt hE2.le
    have hsq0 : Real.sqrt E0 ^ 2 = E0 := Real.sq_sqrt hE0.le
    have hmul : Real.sqrt (E2 * E0) = Real.sqrt E2 * Real.sqrt E0 := Real.sqrt_mul hE2.le E0
    have hid : E2 / R + R * E0 - 2 * Real.sqrt (E2 * E0) =
        (R * Real.sqrt E0 - Real.sqrt E2) ^ 2 / R := by
      have hnum : E2 + R ^ 2 * E0 - 2 * R * Real.sqrt (E2 * E0) =
          (R * Real.sqrt E0 - Real.sqrt E2) ^ 2 := by
        rw [hmul]
        calc
          E2 + R ^ 2 * E0 - 2 * R * (Real.sqrt E2 * Real.sqrt E0)
              = Real.sqrt E2 ^ 2 + R ^ 2 * Real.sqrt E0 ^ 2 -
                  2 * R * (Real.sqrt E2 * Real.sqrt E0) := by rw [hsq2, hsq0]
          _ = (R * Real.sqrt E0 - Real.sqrt E2) ^ 2 := by ring
      field_simp [hR.ne']
      linarith [hnum]
    have hle : 2 * Real.sqrt (E2 * E0) ≤ E2 / R + R * E0 := by
      have hnn : 0 ≤ (R * Real.sqrt E0 - Real.sqrt E2) ^ 2 / R :=
        div_nonneg (sq_nonneg _) hR.le
      linarith [hid, hnn]
    refine ⟨hle, ?_⟩
    constructor
    · intro heq
      have hdiv0 : (R * Real.sqrt E0 - Real.sqrt E2) ^ 2 / R = 0 := by linarith [hid, heq]
      have hsqz : (R * Real.sqrt E0 - Real.sqrt E2) ^ 2 = 0 := (div_eq_zero_iff.mp hdiv0).resolve_right hR.ne'
      have hsub0 : R * Real.sqrt E0 = Real.sqrt E2 := sub_eq_zero.mp (sq_eq_zero_iff.mp hsqz)
      have hs0_pos : 0 < Real.sqrt E0 := Real.sqrt_pos.mpr hE0
      have hR_eq : R = Real.sqrt E2 / Real.sqrt E0 := (eq_div_iff hs0_pos.ne').mpr hsub0
      rwa [← Real.sqrt_div hE2.le E0] at hR_eq
    · intro hR_eq
      have hs0_pos : 0 < Real.sqrt E0 := Real.sqrt_pos.mpr hE0
      rw [hR_eq, Real.sqrt_div hE2.le E0]
      have hsub0 : (Real.sqrt E2 / Real.sqrt E0) * Real.sqrt E0 - Real.sqrt E2 = 0 := by
        field_simp [hs0_pos.ne']
        ring
      have hdiv0 : (Real.sqrt E2 / Real.sqrt E0 * Real.sqrt E0 - Real.sqrt E2) ^ 2 /
          (Real.sqrt E2 / Real.sqrt E0) = 0 := by rw [hsub0]; simp
      have hid' := hid
      rw [hR_eq, Real.sqrt_div hE2.le E0] at hid'
      linarith [hid', hdiv0]
  · intro D hD E2 E0 R hE2 hE0 hR
    have hd1 : HasDerivAt (fun r : ℝ => r ^ (D - 2) * E2)
        (((D - 2 : ℕ) : ℝ) * R ^ (D - 3) * E2) R := by
      have hp := (hasDerivAt_pow (D - 2) R).mul_const E2
      have hexp : D - 2 - 1 = D - 3 := by omega
      exact hp.congr_deriv (by rw [hexp])
    have hd2 : HasDerivAt (fun r : ℝ => r ^ D * E0) ((D : ℝ) * R ^ (D - 1) * E0) R :=
      (hasDerivAt_pow D R).mul_const E0
    refine ⟨hd1.add hd2, ?_⟩
    have hD2 : (0 : ℝ) < ((D - 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < D - 2)
    have h1 : 0 < ((D - 2 : ℕ) : ℝ) * R ^ (D - 3) * E2 :=
      mul_pos (mul_pos hD2 (pow_pos hR _)) hE2
    have h2 : 0 ≤ (D : ℝ) * R ^ (D - 1) * E0 := by positivity
    linarith
  · intro E2 E4 E0 R hE2 hE0 hR
    have hda : HasDerivAt (fun r : ℝ => r * E2) E2 R := by
      simpa using (hasDerivAt_id R).mul_const E2
    have hdb : HasDerivAt (fun r : ℝ => E4 / r) (-(E4 / R ^ 2)) R := by
      have hinv := (hasDerivAt_inv hR.ne').const_mul E4
      have hfun : (fun r : ℝ => E4 * r⁻¹) = (fun r : ℝ => E4 / r) := by
        funext r; rw [div_eq_mul_inv]
      rw [hfun] at hinv
      exact hinv.congr_deriv (by ring)
    have hdc : HasDerivAt (fun r : ℝ => r ^ 3 * E0) (3 * R ^ 2 * E0) R := by
      exact ((hasDerivAt_pow 3 R).mul_const E0).congr_deriv (by norm_num)
    have hder : HasDerivAt (fun r : ℝ => r * E2 + E4 / r + r ^ 3 * E0)
        (E2 - E4 / R ^ 2 + 3 * R ^ 2 * E0) R :=
      ((hda.add hdb).add hdc).congr_deriv (by ring)
    have hcrit : E2 - E4 / (1 : ℝ) ^ 2 + 3 * (1 : ℝ) ^ 2 * E0 = 0 ↔ E4 = E2 + 3 * E0 := by
      norm_num
      constructor <;> intro h <;> linarith
    have hid3 :
        R * E2 + (E2 + 3 * E0) / R + R ^ 3 * E0 - (2 * E2 + 4 * E0) =
          ((R - 1) ^ 2 / R) * (E2 + E0 * ((R + 1) ^ 2 + 2)) := by
      field_simp [hR.ne']
      ring
    have hfac_pos : 0 < E2 + E0 * ((R + 1) ^ 2 + 2) := by
      have hnn : 0 ≤ E0 * ((R + 1) ^ 2 + 2) := by positivity
      linarith
    have hmin3 : 2 * E2 + 4 * E0 ≤ R * E2 + (E2 + 3 * E0) / R + R ^ 3 * E0 := by
      have hnn : 0 ≤ ((R - 1) ^ 2 / R) * (E2 + E0 * ((R + 1) ^ 2 + 2)) :=
        mul_nonneg (div_nonneg (sq_nonneg _) hR.le) hfac_pos.le
      linarith [hid3, hnn]
    refine ⟨hder, hcrit, hid3, hmin3, ?_⟩
    constructor
    · intro heq
      have hprod0 : ((R - 1) ^ 2 / R) * (E2 + E0 * ((R + 1) ^ 2 + 2)) = 0 := by linarith [hid3, heq]
      have hdiv0 : (R - 1) ^ 2 / R = 0 := (mul_eq_zero.mp hprod0).resolve_right hfac_pos.ne'
      have hsq0 : (R - 1) ^ 2 = 0 := (div_eq_zero_iff.mp hdiv0).resolve_right hR.ne'
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
    · rintro rfl
      have h0 : (((1 : ℝ) - 1) ^ 2 / (1 : ℝ)) * (E2 + E0 * (((1 : ℝ) + 1) ^ 2 + 2)) = 0 := by
        simp
      linarith [hid3, h0]

/-- **Pakiet krawędzi `E102`:** twierdzenie Hurwitza `1, 2, 4, 8D` kontra jawne dzielniki zera
w sedenionach `16D` oraz ślady macierzy Gell-Manna z liczbą Casimira `C_F = 4/3` dla `SU(3)`. -/
theorem pakiet_hurwitz_16d_i_su3_casimir :
    ((∀ x y : CD 0, cdNormSq (cdMul x y) = cdNormSq x * cdNormSq y) ∧
     (∀ x y : CD 1, cdNormSq (cdMul x y) = cdNormSq x * cdNormSq y) ∧
     (∀ x y : CD 2, cdNormSq (cdMul x y) = cdNormSq x * cdNormSq y) ∧
     (∀ x y : CD 3, cdNormSq (cdMul x y) = cdNormSq x * cdNormSq y) ∧
     (∃ u v : CD 4, cdNormSq u = 2 ∧ cdNormSq v = 2 ∧ cdMul u v = cdZero 4) ∧
     (∀ d : ℕ, (d + 1) + 1 = 4 ↔ d = 2) ∧
     (∀ nf : ℕ, 2 * nf < 11 * 3 ↔ nf ≤ 16)) ∧
    ((∀ a : Fin 8, dagM (gellMann a) = gellMann a ∧ trM (gellMann a) = 0) ∧
     (∀ a b : Fin 8, trM (mulM (gellMann a) (gellMann b)) = if a = b then 2 else 0) ∧
     (fun i j : Fin 3 =>
         ∑ a : Fin 8, mulM (smulM (1 / 2) (gellMann a)) (smulM (1 / 2) (gellMann a)) i j) =
       smulM (4 / 3 : ℂ) (idM 3) ∧
     ((3 : ℚ) / (4 / 3 : ℚ) = 9 / 4)) :=
  ⟨hurwitz_kompozycja_i_dzielniki_zera_16d, su3_gell_mann_casimir_cztery_trzecie⟩

end LekcjaModulo.FizykaStaleZjawiska
