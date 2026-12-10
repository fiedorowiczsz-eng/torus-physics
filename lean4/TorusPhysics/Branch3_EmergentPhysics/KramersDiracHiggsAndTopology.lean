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
import TorusPhysics.Branch3_EmergentPhysics.WeinbergKoideAndQuantumInfo

/-!
# Branch III — Kramers T² = -I, Pauli g_s = 2, Chiral Dirac, Higgs & Topological Quanta

Wave 2.0 modular proof unit (extracted from `LekcjaModulo.FizykaStaleZjawiska`).
Proves Kramers degeneracy on Hopf spinors & `ℂⁿ`, `g_s = 2`, 4×4 Dirac equation, `U(1)`/`SU(2)` Higgs,
Cooper flux `h/2e`, Dirac monopole quantization, and integer Hall conductance `e²/h`.
-/

set_option autoImplicit false

namespace LekcjaModulo.FizykaStaleZjawiska

open Complex Real Finset
open LekcjaModulo.FizykaNoweMosty

/-! ## 4. Degeneracja Kramersa (`T² = −I`), Czynnik `g_s = 2` i Równanie Diraca -/

/-- Antyunitarne odwrócenie czasu na pojedynczym spinorze Hopfa `T(u, v) = (−v*, u*)`. -/
def odwrocCzasSpinor (ψ : ℂ × ℂ) : ℂ × ℂ :=
  (-star ψ.2, star ψ.1)

/-- Hermitowski iloczyn skalarny dwóch spinorów `ℂ × ℂ`. -/
def iloczynSpinor (φ ψ : ℂ × ℂ) : ℂ :=
  star φ.1 * ψ.1 + star φ.2 * ψ.2

/-- **Degeneracja Kramersa na pojedynczym spinorze Hopfa (`S³ → S²`):**
`T² = -I`, `⟨ψ, Tψ⟩ = 0` oraz wektor kierunku na sferze Blocha odwraca znak dokładnie do antypodu! -/
theorem kramers_spinor_hopf_antypoda (φ ψ : ℂ × ℂ) :
    odwrocCzasSpinor (odwrocCzasSpinor ψ) = (-ψ.1, -ψ.2) ∧
    iloczynSpinor ψ (odwrocCzasSpinor ψ) = 0 ∧
    iloczynSpinor (odwrocCzasSpinor φ) (odwrocCzasSpinor ψ) = star (iloczynSpinor φ ψ) ∧
    ‖(odwrocCzasSpinor ψ).1‖ ^ 2 + ‖(odwrocCzasSpinor ψ).2‖ ^ 2 = ‖ψ.1‖ ^ 2 + ‖ψ.2‖ ^ 2 ∧
    (let v := GrafPokrycWynikan.czterowektorFaz ψ.1 ψ.2
     GrafPokrycWynikan.czterowektorFaz (odwrocCzasSpinor ψ).1 (odwrocCzasSpinor ψ).2 =
       (v.1, -v.2.1, -v.2.2.1, -v.2.2.2)) := by
  dsimp only [odwrocCzasSpinor, iloczynSpinor, GrafPokrycWynikan.czterowektorFaz]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · ext <;> simp
  · simp; ring
  · simp; ring
  · rw [norm_neg, norm_star, norm_star]; ring
  · have hns1 : Complex.normSq (-star ψ.2) = Complex.normSq ψ.2 := by
      rw [Complex.normSq_neg, Complex.star_def, Complex.normSq_conj]
    have hns2 : Complex.normSq (star ψ.1) = Complex.normSq ψ.1 := by
      rw [Complex.star_def, Complex.normSq_conj]
    have hcross : -star ψ.2 * star (star ψ.1) = -(ψ.1 * star ψ.2) := by
      simp only [Complex.star_def, Complex.conj_conj]
      ring
    rw [hns1, hns2, hcross, neg_re, neg_im]
    ext <;> dsimp <;> ring

/-- Ogólny antyunitarny operator odwrócenia czasu `T ψ = J · (ψ*)` na przestrzeni `ℂⁿ`. -/
def antyunitarnyT {n : ℕ} (J : MacierzC n) (ψ : Fin n → ℂ) : Fin n → ℂ :=
  wektorDzialaj J (fun i => star (ψ i))

/-- **Ogólne Twierdzenie Kramersa (1930) na `MacierzC n`:**
dla dowolnego hamiltonianu `H` komutującego z antyunitarnym operatorem `T` spełniającym
`T² = −I` (`J` unitarne), każdy stan własny `H ψ = E ψ` (`E ∈ ℝ`, `ψ ≠ 0`) posiada
ściśle ortogonalnego, niezerowego partnera `T ψ` o **tej samej energii `E`**. -/
theorem twierdzenie_kramersa_degeneracja_widma {n : ℕ}
    (H J : MacierzC n) (hJ : Unitarna J)
    (hT2 : ∀ φ : Fin n → ℂ, antyunitarnyT J (antyunitarnyT J φ) = fun i => -φ i)
    (hHT : ∀ φ : Fin n → ℂ,
      antyunitarnyT J (wektorDzialaj H φ) = wektorDzialaj H (antyunitarnyT J φ))
    (ψ : Fin n → ℂ) (hψ : ∑ i : Fin n, ‖ψ i‖ ^ 2 ≠ 0) (E : ℝ)
    (heig : wektorDzialaj H ψ = fun i => (E : ℂ) * ψ i) :
    iloczynSkalarnyC ψ (antyunitarnyT J ψ) = 0 ∧
    (∑ i : Fin n, ‖antyunitarnyT J ψ i‖ ^ 2) = (∑ i : Fin n, ‖ψ i‖ ^ 2) ∧
    (∑ i : Fin n, ‖antyunitarnyT J ψ i‖ ^ 2) ≠ 0 ∧
    wektorDzialaj H (antyunitarnyT J ψ) = fun i => (E : ℂ) * antyunitarnyT J ψ i := by
  have hanti_ip : ∀ α β : Fin n → ℂ,
      iloczynSkalarnyC (antyunitarnyT J α) (antyunitarnyT J β) = star (iloczynSkalarnyC α β) := by
    intro α β
    dsimp [antyunitarnyT]
    rw [iloczynSkalarnyC_unitarna J hJ]
    dsimp [iloczynSkalarnyC]
    simp only [map_sum, map_mul, Complex.conj_conj]
  have hnorm_T : ∑ i : Fin n, ‖antyunitarnyT J ψ i‖ ^ 2 = ∑ i : Fin n, ‖ψ i‖ ^ 2 := by
    have hc := hanti_ip ψ ψ
    rw [iloczynSkalarnyC_self, iloczynSkalarnyC_self, Complex.star_def, Complex.conj_ofReal] at hc
    exact Complex.ofReal_injective hc
  have hTψ_ne : (∑ i : Fin n, ‖antyunitarnyT J ψ i‖ ^ 2) ≠ 0 := by
    rw [hnorm_T]; exact hψ
  have hort : iloczynSkalarnyC ψ (antyunitarnyT J ψ) = 0 := by
    have h1 := hanti_ip ψ (antyunitarnyT J ψ)
    rw [hT2 ψ] at h1
    have hneg : iloczynSkalarnyC (antyunitarnyT J ψ) (fun i => -ψ i) =
        -iloczynSkalarnyC (antyunitarnyT J ψ) ψ := by
      dsimp [iloczynSkalarnyC]; simp only [mul_neg, Finset.sum_neg_distrib]
    have hrev : iloczynSkalarnyC (antyunitarnyT J ψ) ψ = star (iloczynSkalarnyC ψ (antyunitarnyT J ψ)) :=
      (iloczynSkalarnyC_conj_symm _ _).symm
    simp only [hneg, hrev, Complex.star_def] at h1
    have hstar0 : (starRingEnd ℂ) (iloczynSkalarnyC ψ (antyunitarnyT J ψ)) = 0 := by
      have h2z : (2 : ℂ) * (starRingEnd ℂ) (iloczynSkalarnyC ψ (antyunitarnyT J ψ)) = 0 := by
        linear_combination h1.symm
      exact (mul_eq_zero.mp h2z).resolve_left (by norm_num)
    rw [← Complex.conj_conj (iloczynSkalarnyC ψ (antyunitarnyT J ψ)), hstar0, map_zero]
  have heigT : wektorDzialaj H (antyunitarnyT J ψ) = fun i => (E : ℂ) * antyunitarnyT J ψ i := by
    rw [← hHT ψ, heig]
    funext i
    dsimp [antyunitarnyT, wektorDzialaj]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    simp only [map_mul, Complex.conj_ofReal]
    ring
  exact ⟨hort, hnorm_T, hTψ_ne, heigT⟩

/-- Blokowe złożenie macierzy Pauliego na przestrzeni dwuspinorowej `Fin (2 * m) → ℂ`
(bez duplikowania struktur macierzowych — na wprost na `Fin (m + m) → Fin (m + m) → ℂ`). -/
def blok2x2 {m : ℕ} (M00 M01 M10 M11 : MacierzC m) : MacierzC (m + m) :=
  fun i j =>
    if hi : i.val < m then
      if hj : j.val < m then M00 ⟨i.val, hi⟩ ⟨j.val, hj⟩
      else M01 ⟨i.val, hi⟩ ⟨j.val - m, by omega⟩
    else
      if hj : j.val < m then M10 ⟨i.val - m, by omega⟩ ⟨j.val, hj⟩
      else M11 ⟨i.val - m, by omega⟩ ⟨j.val - m, by omega⟩

private lemma mulM_blok2x2 {m : ℕ}
    (A00 A01 A10 A11 B00 B01 B10 B11 : MacierzC m) :
    mulM (blok2x2 A00 A01 A10 A11) (blok2x2 B00 B01 B10 B11) =
      blok2x2
        (addM (mulM A00 B00) (mulM A01 B10)) (addM (mulM A00 B01) (mulM A01 B11))
        (addM (mulM A10 B00) (mulM A11 B10)) (addM (mulM A10 B01) (mulM A11 B11)) := by
  funext i k
  dsimp [mulM, blok2x2, addM]
  have hsplit : ∀ f : Fin (m + m) → ℂ,
      (∑ j : Fin (m + m), f j) =
        (∑ j : Fin m, f ⟨j.val, by omega⟩) + (∑ j : Fin m, f ⟨j.val + m, by omega⟩) := by
    intro f
    rw [Fin.sum_univ_add]
    congr 1 <;> refine Finset.sum_congr rfl (fun j _ => by congr 1; ext; dsimp; omega)
  rw [hsplit]
  by_cases hi : i.val < m <;> by_cases hk : k.val < m <;> simp only [hi, hk, ↓reduceDIte]
  · congr 1 <;> refine Finset.sum_congr rfl (fun j _ => ?_)
    · have hj1 : j.val < m := j.isLt
      simp [hj1]
    · have hj2 : ¬ (j.val + m < m) := by omega
      simp [hj2]
  · congr 1 <;> refine Finset.sum_congr rfl (fun j _ => ?_)
    · have hj1 : j.val < m := j.isLt
      simp [hj1]
    · have hj2 : ¬ (j.val + m < m) := by omega
      simp [hj2]
  · congr 1 <;> refine Finset.sum_congr rfl (fun j _ => ?_)
    · have hj1 : j.val < m := j.isLt
      simp [hj1]
    · have hj2 : ¬ (j.val + m < m) := by omega
      simp [hj2]
  · congr 1 <;> refine Finset.sum_congr rfl (fun j _ => ?_)
    · have hj1 : j.val < m := j.isLt
      simp [hj1]
    · have hj2 : ¬ (j.val + m < m) := by omega
      simp [hj2]

private lemma addM_blok2x2 {m : ℕ}
    (A00 A01 A10 A11 B00 B01 B10 B11 : MacierzC m) :
    addM (blok2x2 A00 A01 A10 A11) (blok2x2 B00 B01 B10 B11) =
      blok2x2 (addM A00 B00) (addM A01 B01) (addM A10 B10) (addM A11 B11) := by
  funext i j; dsimp [addM, blok2x2]; by_cases hi : i.val < m <;> by_cases hj : j.val < m <;> simp [hi, hj]

private lemma subM_blok2x2 {m : ℕ}
    (A00 A01 A10 A11 B00 B01 B10 B11 : MacierzC m) :
    subM (blok2x2 A00 A01 A10 A11) (blok2x2 B00 B01 B10 B11) =
      blok2x2 (subM A00 B00) (subM A01 B01) (subM A10 B10) (subM A11 B11) := by
  funext i j; dsimp [subM, blok2x2]; by_cases hi : i.val < m <;> by_cases hj : j.val < m <;> simp [hi, hj]

private lemma smulM_blok2x2 {m : ℕ} (c : ℂ)
    (A00 A01 A10 A11 : MacierzC m) :
    smulM c (blok2x2 A00 A01 A10 A11) =
      blok2x2 (smulM c A00) (smulM c A01) (smulM c A10) (smulM c A11) := by
  funext i j; dsimp [smulM, blok2x2]; by_cases hi : i.val < m <;> by_cases hj : j.val < m <;> simp [hi, hj]

private lemma congr_blok2x2 {m : ℕ}
    {A00 A01 A10 A11 B00 B01 B10 B11 : MacierzC m}
    (h00 : A00 = B00) (h01 : A01 = B01) (h10 : A10 = B10) (h11 : A11 = B11) :
    blok2x2 A00 A01 A10 A11 = blok2x2 B00 B01 B10 B11 := by
  subst h00 h01 h10 h11; rfl

/-- **Czynnik żyromagnetyczny `g_s = 2` z nieprzemiennej algebry operatora Pauliego–Diraca (`σ · Π`):**
kwadrat `2×2` blokowego operatora `D = σ · Π` daje dokładnie część kinetyczną `(Π₁² + Π₂² + Π₃²) ⊗ I₂`
plus sprzężenie spin-pole magnetyczne `−2 q (S · B)` przy `[Π_a, Π_b] = i q ε_{abc} B_c` i `S = ½ σ`. -/
theorem pauli_dirac_czynnik_zyromagnetyczny_dwa {m : ℕ}
    (P1 P2 P3 B₁ B₂ B₃ : MacierzC m) (q : ℂ)
    (h12 : subM (mulM P1 P2) (mulM P2 P1) = smulM (Complex.I * q) B₃)
    (h23 : subM (mulM P2 P3) (mulM P3 P2) = smulM (Complex.I * q) B₁)
    (h31 : subM (mulM P3 P1) (mulM P1 P3) = smulM (Complex.I * q) B₂) :
    let D : MacierzC (m + m) := blok2x2 P3 (subM P1 (smulM Complex.I P2)) (addM P1 (smulM Complex.I P2)) (smulM (-1) P3)
    let P_sq : MacierzC m := addM (addM (mulM P1 P1) (mulM P2 P2)) (mulM P3 P3)
    let zM : MacierzC m := fun _ _ => 0
    let S₁ : MacierzC (m + m) := blok2x2 zM (smulM (1 / 2) (idM m)) (smulM (1 / 2) (idM m)) zM
    let S₂ : MacierzC (m + m) := blok2x2 zM (smulM (-Complex.I / 2) (idM m)) (smulM (Complex.I / 2) (idM m)) zM
    let S₃ : MacierzC (m + m) := blok2x2 (smulM (1 / 2) (idM m)) zM zM (smulM (-1 / 2) (idM m))
    let SB_prod : MacierzC (m + m) :=
      addM
        (addM (mulM S₁ (blok2x2 B₁ zM zM B₁)) (mulM S₂ (blok2x2 B₂ zM zM B₂)))
        (mulM S₃ (blok2x2 B₃ zM zM B₃))
    mulM D D = subM (blok2x2 P_sq zM zM P_sq) (smulM (2 * q) SB_prod) := by
  dsimp only
  have hzeroL : ∀ X : MacierzC m, mulM (fun _ _ => (0 : ℂ)) X = fun _ _ => 0 := by
    intro X; funext r c; dsimp [mulM]; simp
  have hzeroR : ∀ X : MacierzC m, mulM X (fun _ _ => (0 : ℂ)) = fun _ _ => 0 := by
    intro X; funext r c; dsimp [mulM]; simp
  have h12' := fun r c => congrFun (congrFun h12 r) c
  have h23' := fun r c => congrFun (congrFun h23 r) c
  have h31' := fun r c => congrFun (congrFun h31 r) c
  dsimp [subM, smulM] at h12' h23' h31'
  simp only [mulM_blok2x2, addM_blok2x2, subM_blok2x2, smulM_blok2x2,
    hzeroL, hzeroR, mulM_sub_left, mulM_sub_right, mulM_add_left, mulM_add_right,
    mulM_smul_left, mulM_smul_right, mulM_id_left]
  apply congr_blok2x2
  · funext r c; dsimp [addM, subM, smulM]
    linear_combination Complex.I * h12' r c - (mulM P2 P2 r c - q * B₃ r c) * Complex.I_sq
  · funext r c; dsimp [addM, subM, smulM]
    linear_combination Complex.I * h23' r c + h31' r c + (q * B₁ r c) * Complex.I_sq
  · funext r c; dsimp [addM, subM, smulM]
    linear_combination Complex.I * h23' r c - h31' r c + (q * B₁ r c) * Complex.I_sq
  · funext r c; dsimp [addM, subM, smulM]
    linear_combination -Complex.I * h12' r c - (mulM P2 P2 r c + q * B₃ r c) * Complex.I_sq

/-- Relatywistyczny hamiltonian Diraca `H(p, m) : MacierzC 4` w bazie chiralnej Weyla. -/
def hamiltonianDiraca (px py pz m : ℝ) : MacierzC 4 := fun i j =>
  match i.val, j.val with
  | 0, 0 => -pz
  | 0, 1 => -(px : ℂ) + Complex.I * (py : ℂ)
  | 0, 2 => (m : ℂ)
  | 1, 0 => -(px : ℂ) - Complex.I * (py : ℂ)
  | 1, 1 => (pz : ℂ)
  | 1, 3 => (m : ℂ)
  | 2, 0 => (m : ℂ)
  | 2, 2 => (pz : ℂ)
  | 2, 3 => (px : ℂ) - Complex.I * (py : ℂ)
  | 3, 1 => (m : ℂ)
  | 3, 2 => (px : ℂ) + Complex.I * (py : ℂ)
  | 3, 3 => -(pz : ℂ)
  | _, _ => 0

/-- Operator chiralności `γ₅ = diag(−1, −1, 1, 1)`. -/
def macierzGamma5 : MacierzC 4 := fun i j =>
  if i = j then if i.val < 2 then (-1 : ℂ) else (1 : ℂ) else 0

/-- **Relatywistyczne równanie Diraca (1928) na `MacierzC 4`:**
hamiltonian `H_D` jest ściśle hermitowski, `H_D² = (p² + m²) I₄` (wymuszając gałęzie energii
`E² = p² + m²` i przerwę masową `|E| ≥ |m|`), a dla `m = 0` komutuje z `γ₅` (zachowanie chiralności). -/
theorem rownanie_diraca_kwadrat_widmo_i_chiralnosc (px py pz m : ℝ)
    (ψ : Fin 4 → ℂ) (hψ : ∑ i : Fin 4, ‖ψ i‖ ^ 2 = 1) (E : ℝ) :
    let H := hamiltonianDiraca px py pz m
    let γ5 := macierzGamma5
    dagM H = H ∧
    mulM H H = smulM ((px ^ 2 + py ^ 2 + pz ^ 2 + m ^ 2 : ℝ) : ℂ) (idM 4) ∧
    (m = 0 → komutatorM H γ5 = fun _ _ => 0) ∧
    (wektorDzialaj H ψ = (fun i => (E : ℂ) * ψ i) →
      E ^ 2 = px ^ 2 + py ^ 2 + pz ^ 2 + m ^ 2 ∧ m ^ 2 ≤ E ^ 2) := by
  dsimp only
  have hdag : dagM (hamiltonianDiraca px py pz m) = hamiltonianDiraca px py pz m := by
    funext i j
    fin_cases i <;> fin_cases j <;>
      (simp [dagM, hamiltonianDiraca, Complex.conj_ofReal, Complex.conj_I]; try ring)
  have hsq : mulM (hamiltonianDiraca px py pz m) (hamiltonianDiraca px py pz m) =
      smulM ((px ^ 2 + py ^ 2 + pz ^ 2 + m ^ 2 : ℝ) : ℂ) (idM 4) := by
    funext i j
    fin_cases i <;> fin_cases j <;>
      (simp [mulM, hamiltonianDiraca, smulM, idM, Fin.sum_univ_four]
       try ring_nf
       try simp only [Complex.I_sq]
       try ring)
  refine ⟨hdag, hsq, ?_, ?_⟩
  · rintro rfl
    funext i j
    fin_cases i <;> fin_cases j <;>
      (simp [komutatorM, subM, mulM, hamiltonianDiraca, macierzGamma5]
       try ring)
  · intro heig
    have hH2 : wektorDzialaj (mulM (hamiltonianDiraca px py pz m) (hamiltonianDiraca px py pz m)) ψ =
        fun i => ((E ^ 2 : ℝ) : ℂ) * ψ i := by
      rw [wektorDzialaj_mul, heig]
      have hsc : wektorDzialaj (hamiltonianDiraca px py pz m) (fun j => (E : ℂ) * ψ j) =
          fun i => (E : ℂ) * wektorDzialaj (hamiltonianDiraca px py pz m) ψ i := by
        funext i; dsimp [wektorDzialaj]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun j _ => by ring)
      rw [hsc, heig]
      funext i; push_cast; ring
    have hH2_rhs : wektorDzialaj (mulM (hamiltonianDiraca px py pz m) (hamiltonianDiraca px py pz m)) ψ =
        fun i => ((px ^ 2 + py ^ 2 + pz ^ 2 + m ^ 2 : ℝ) : ℂ) * ψ i := by
      rw [hsq]
      funext i
      dsimp [wektorDzialaj, smulM, idM]
      simp
    have hdiff := congrArg (fun f => iloczynSkalarnyC ψ f) (hH2.symm.trans hH2_rhs)
    have hnorm1 : iloczynSkalarnyC ψ ψ = 1 := by
      rw [iloczynSkalarnyC_self, hψ, Complex.ofReal_one]
    rw [iloczynSkalarnyC_smul_right, iloczynSkalarnyC_smul_right, hnorm1, mul_one, mul_one] at hdiff
    have heq : E ^ 2 = px ^ 2 + py ^ 2 + pz ^ 2 + m ^ 2 := Complex.ofReal_injective hdiff
    refine ⟨heq, ?_⟩
    nlinarith [sq_nonneg px, sq_nonneg py, sq_nonneg pz]

/-! ## 5. Mechanizm Andersona–Higgsa, Kwant Strumienia `h/(2e)`, Monopol Diraca i Efekt Halla -/

private lemma norm_one_sub_exp_I_sq (b : ℝ) :
    ‖1 - Complex.exp (Complex.I * (b : ℂ))‖ ^ 2 = 4 * Real.sin (b / 2) ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  have hexp : Complex.exp (Complex.I * (b : ℂ)) =
      ((Real.cos b : ℝ) : ℂ) + Complex.I * ((Real.sin b : ℝ) : ℂ) := by
    rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    ring
  rw [hexp]
  simp only [sub_re, sub_im, one_re, one_im, add_re, add_im, mul_re, mul_im,
    Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
  have hsc : Real.cos b ^ 2 + Real.sin b ^ 2 = 1 := Real.cos_sq_add_sin_sq b
  have hcos_half : Real.cos b = 1 - 2 * Real.sin (b / 2) ^ 2 := by
    have h2 : b = 2 * (b / 2) := by ring
    conv_lhs => rw [h2, Real.cos_two_mul']
    have hsc2 := Real.cos_sq_add_sin_sq (b / 2)
    linarith
  linarith

private lemma four_sin_sq_half_bounds (v b : ℝ) (hb : |b| ≤ 2) :
    v ^ 2 * b ^ 2 - (v ^ 2 / 8) * b ^ 4 ≤ 4 * v ^ 2 * Real.sin (b / 2) ^ 2 ∧
    4 * v ^ 2 * Real.sin (b / 2) ^ 2 ≤ v ^ 2 * b ^ 2 := by
  have hle : |b / 2| ≤ 1 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hsin_up : Real.sin (b / 2) ^ 2 ≤ (b / 2) ^ 2 := Real.sin_sq_le_sq
  have hsin_lo : (b / 2) ^ 2 - (b / 2) ^ 4 / 3 ≤ Real.sin (b / 2) ^ 2 := by
    have habs : |b / 2| - |b / 2| ^ 3 / 6 ≤ |Real.sin (b / 2)| := by
      wlog hx : 0 ≤ b / 2
      · have hlt : b / 2 < 0 := lt_of_not_ge hx
        have hpos : 0 ≤ -(b / 2) := neg_nonneg.mpr hlt.le
        have hle_pi : -(b / 2) ≤ Real.pi := by linarith [Real.two_le_pi, (abs_le.mp hle).1]
        have hs := Real.sin_ge_sub_cube hpos
        rw [abs_of_neg hlt, ← abs_neg (Real.sin (b / 2)), ← Real.sin_neg (b / 2),
          abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hpos hle_pi)]
        exact hs
      · have hle_pi : b / 2 ≤ Real.pi := by linarith [Real.two_le_pi, (abs_le.mp hle).2]
        rw [abs_of_nonneg hx, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hx hle_pi)]
        exact Real.sin_ge_sub_cube hx
    have hnn_b : 0 ≤ |b / 2| := abs_nonneg _
    have hsub_nn : 0 ≤ |b / 2| - |b / 2| ^ 3 / 6 := by
      have hp : |b / 2| ^ 3 ≤ |b / 2| := by
        have hsq1 : |b / 2| ^ 2 ≤ 1 := by nlinarith
        nlinarith
      linarith
    have hsq := pow_le_pow_left₀ hsub_nn habs 2
    rw [sq_abs] at hsq
    have hpow6 : 0 ≤ (b / 2) ^ 6 / 36 := by positivity
    calc (b / 2) ^ 2 - (b / 2) ^ 4 / 3
        ≤ (b / 2) ^ 2 - (b / 2) ^ 4 / 3 + (b / 2) ^ 6 / 36 := le_add_of_nonneg_right hpow6
      _ = (|b / 2| - |b / 2| ^ 3 / 6) ^ 2 := by
        have hab2 : |b / 2| ^ 2 = (b / 2) ^ 2 := sq_abs _
        calc (b / 2) ^ 2 - (b / 2) ^ 4 / 3 + (b / 2) ^ 6 / 36
            = |b / 2| ^ 2 - |b / 2| ^ 4 / 3 + |b / 2| ^ 6 / 36 := by
              rw [show |b / 2| ^ 4 = (|b / 2| ^ 2) ^ 2 by ring,
                  show |b / 2| ^ 6 = (|b / 2| ^ 2) ^ 3 by ring, hab2]; ring
          _ = (|b / 2| - |b / 2| ^ 3 / 6) ^ 2 := by ring
      _ ≤ Real.sin (b / 2) ^ 2 := hsq
  have hv_nn : 0 ≤ 4 * v ^ 2 := by positivity
  refine ⟨?_, ?_⟩
  · have h4 := mul_le_mul_of_nonneg_left hsin_lo hv_nn
    have hdiff : 4 * v ^ 2 * ((b / 2) ^ 2 - (b / 2) ^ 4 / 3) -
        (v ^ 2 * b ^ 2 - (v ^ 2 / 8) * b ^ 4) = (v * b ^ 2) ^ 2 / 24 := by ring
    have hnn_d : 0 ≤ (v * b ^ 2) ^ 2 / 24 := by positivity
    linarith
  · have h4 := mul_le_mul_of_nonneg_left hsin_up hv_nn
    have heq4 : 4 * v ^ 2 * (b / 2) ^ 2 = v ^ 2 * b ^ 2 := by ring
    linarith

private lemma mass_term_unique (v m_kw C : ℝ)
    (hbound : ∀ b : ℝ, 0 < b → b ≤ 2 →
      |4 * v ^ 2 * Real.sin (b / 2) ^ 2 - m_kw * b ^ 2| ≤ C * b ^ 3) :
    m_kw = v ^ 2 := by
  by_contra hne
  have hdiff_pos : 0 < |v ^ 2 - m_kw| := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hne))
  let Cabs := max C 0 + v ^ 2 / 8 + 1
  have hCabs_pos : 0 < Cabs := by positivity
  let b : ℝ := min 1 (|v ^ 2 - m_kw| / (2 * Cabs))
  have hb_pos : 0 < b := lt_min one_pos (div_pos hdiff_pos (by positivity))
  have hb_le1 : b ≤ 1 := min_le_left _ _
  have hb_le2 : b ≤ 2 := hb_le1.trans (by norm_num)
  have hb_abs : |b| ≤ 2 := abs_le.mpr ⟨by linarith, hb_le2⟩
  have h1 := hbound b hb_pos hb_le2
  have hbounds := four_sin_sq_half_bounds v b hb_abs
  have h2 : |4 * v ^ 2 * Real.sin (b / 2) ^ 2 - v ^ 2 * b ^ 2| ≤ (v ^ 2 / 8) * b ^ 4 :=
    abs_le.mpr ⟨by linarith [hbounds.1], by linarith [hbounds.2]⟩
  have htri : |v ^ 2 - m_kw| * b ^ 2 ≤ (C + v ^ 2 / 8) * b ^ 3 := by
    have hb4_le : (v ^ 2 / 8) * b ^ 4 ≤ (v ^ 2 / 8) * b ^ 3 := by
      have hb3 : b ^ 4 ≤ b ^ 3 := by
        calc b ^ 4 = b ^ 3 * b := by ring
          _ ≤ b ^ 3 * 1 := mul_le_mul_of_nonneg_left hb_le1 (by positivity)
          _ = b ^ 3 := by ring
      exact mul_le_mul_of_nonneg_left hb3 (by positivity)
    calc |v ^ 2 - m_kw| * b ^ 2
        = |(v ^ 2 * b ^ 2 - 4 * v ^ 2 * Real.sin (b / 2) ^ 2) +
            (4 * v ^ 2 * Real.sin (b / 2) ^ 2 - m_kw * b ^ 2)| := by
          rw [show (v ^ 2 * b ^ 2 - 4 * v ^ 2 * Real.sin (b / 2) ^ 2) +
              (4 * v ^ 2 * Real.sin (b / 2) ^ 2 - m_kw * b ^ 2) = (v ^ 2 - m_kw) * b ^ 2 by ring,
            abs_mul, abs_of_nonneg (sq_nonneg b)]
      _ ≤ |v ^ 2 * b ^ 2 - 4 * v ^ 2 * Real.sin (b / 2) ^ 2| +
            |4 * v ^ 2 * Real.sin (b / 2) ^ 2 - m_kw * b ^ 2| := abs_add_le _ _
      _ = |4 * v ^ 2 * Real.sin (b / 2) ^ 2 - v ^ 2 * b ^ 2| +
            |4 * v ^ 2 * Real.sin (b / 2) ^ 2 - m_kw * b ^ 2| := by rw [abs_sub_comm]
      _ ≤ (v ^ 2 / 8) * b ^ 4 + C * b ^ 3 := add_le_add h2 h1
      _ ≤ (C + v ^ 2 / 8) * b ^ 3 := by linarith
  have hb_div : |v ^ 2 - m_kw| ≤ Cabs * b := by
    have hb_sq_pos : 0 < b ^ 2 := sq_pos_of_pos hb_pos
    have hc_le : C + v ^ 2 / 8 ≤ Cabs := by
      dsimp only [Cabs]
      linarith [le_max_left C 0]
    have hmul_b : |v ^ 2 - m_kw| * b ^ 2 ≤ (Cabs * b) * b ^ 2 := by
      calc |v ^ 2 - m_kw| * b ^ 2 ≤ (C + v ^ 2 / 8) * b ^ 3 := htri
        _ = ((C + v ^ 2 / 8) * b) * b ^ 2 := by ring
        _ ≤ (Cabs * b) * b ^ 2 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc_le hb_pos.le) hb_sq_pos.le
    exact le_of_mul_le_mul_right hmul_b hb_sq_pos
  have hb_lt : b ≤ |v ^ 2 - m_kw| / (2 * Cabs) := min_le_right _ _
  have hcontra : |v ^ 2 - m_kw| ≤ |v ^ 2 - m_kw| / 2 := by
    calc |v ^ 2 - m_kw| ≤ Cabs * b := hb_div
      _ ≤ Cabs * (|v ^ 2 - m_kw| / (2 * Cabs)) := mul_le_mul_of_nonneg_left hb_lt hCabs_pos.le
      _ = |v ^ 2 - m_kw| / 2 := by field_simp [hCabs_pos.ne']
  linarith

/-- **Mechanizm Andersona–Higgsa–Meissnera na sieci cechowania `U(1)`:**
kondensat `Ψ_x = v exp(i θ_x)` (`v > 0`) pochłania fazę Nambu–Goldstone'a w polu `B_x = A_x − Δθ_x`,
generując ściśle dodatnią masę bozonu cechowania `m_kw = v²` (`4 v² sin²(B/2)`). -/
theorem mechanizm_andersona_higgsa_u1 {N : ℕ} [NeZero N]
    (v : ℝ) (hv : 0 < v) (θ A : ZMod N → ℝ) (x : ZMod N) :
    let Ψ : ZMod N → ℂ := fun y => (v : ℂ) * Complex.exp (Complex.I * (θ y : ℂ))
    let U : ZMod N → ℂ := fun y => Complex.exp (Complex.I * (A y : ℂ))
    let g : ZMod N → ℂ := fun y => Complex.exp (-Complex.I * (θ y : ℂ))
    let B : ZMod N → ℝ := fun y => A y - (θ (y + 1) - θ y)
    g x * Ψ x = (v : ℂ) ∧
    g (x + 1) * U x * star (g x) = Complex.exp (Complex.I * (B x : ℂ)) ∧
    ‖Ψ (x + 1) - U x * Ψ x‖ ^ 2 = 4 * v ^ 2 * Real.sin (B x / 2) ^ 2 ∧
    (∀ b : ℝ, |b| ≤ 2 →
      v ^ 2 * b ^ 2 - (v ^ 2 / 8) * b ^ 4 ≤ 4 * v ^ 2 * Real.sin (b / 2) ^ 2 ∧
      4 * v ^ 2 * Real.sin (b / 2) ^ 2 ≤ v ^ 2 * b ^ 2) ∧
    (∀ m_kw C : ℝ,
      (∀ b : ℝ, 0 < b → b ≤ 2 → |4 * v ^ 2 * Real.sin (b / 2) ^ 2 - m_kw * b ^ 2| ≤ C * b ^ 3) →
      m_kw = v ^ 2) := by
  dsimp only
  refine ⟨?_, ?_, ?_, fun b hb => four_sin_sq_half_bounds v b hb, fun m_kw C h => mass_term_unique v m_kw C h⟩
  · calc
      Complex.exp (-Complex.I * (θ x : ℂ)) * ((v : ℂ) * Complex.exp (Complex.I * (θ x : ℂ)))
          = (v : ℂ) * (Complex.exp (-Complex.I * (θ x : ℂ)) * Complex.exp (Complex.I * (θ x : ℂ))) := by ring
      _ = (v : ℂ) * Complex.exp ((-Complex.I * (θ x : ℂ)) + (Complex.I * (θ x : ℂ))) := by
          rw [← Complex.exp_add]
      _ = (v : ℂ) := by
          rw [show (-Complex.I * (θ x : ℂ)) + (Complex.I * (θ x : ℂ)) = 0 by ring,
            Complex.exp_zero, mul_one]
  · have hstar : star (Complex.exp (-Complex.I * (θ x : ℂ))) = Complex.exp (Complex.I * (θ x : ℂ)) := by
      rw [Complex.star_def, ← Complex.exp_conj]
      congr 1
      simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal]
      ring
    rw [hstar, mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  · have hphase : ‖Complex.exp (Complex.I * (θ (x + 1) : ℂ))‖ = 1 := by
      rw [mul_comm]
      exact Complex.norm_exp_ofReal_mul_I _
    let bx : ℝ := A x - (θ (x + 1) - θ x)
    have hdiff_id :
        (v : ℂ) * Complex.exp (Complex.I * (θ (x + 1) : ℂ)) -
            Complex.exp (Complex.I * (A x : ℂ)) * ((v : ℂ) * Complex.exp (Complex.I * (θ x : ℂ))) =
          ((v : ℂ) * Complex.exp (Complex.I * (θ (x + 1) : ℂ))) *
            (1 - Complex.exp (Complex.I * (bx : ℂ))) := by
      have hid : Complex.exp (Complex.I * (θ (x + 1) : ℂ)) *
            Complex.exp (Complex.I * (bx : ℂ)) =
          Complex.exp (Complex.I * (A x : ℂ)) * Complex.exp (Complex.I * (θ x : ℂ)) := by
        rw [← Complex.exp_add, ← Complex.exp_add]
        congr 1; simp only [bx]; push_cast; ring
      calc
        (v : ℂ) * Complex.exp (Complex.I * (θ (x + 1) : ℂ)) -
            Complex.exp (Complex.I * (A x : ℂ)) * ((v : ℂ) * Complex.exp (Complex.I * (θ x : ℂ)))
            = (v : ℂ) * Complex.exp (Complex.I * (θ (x + 1) : ℂ)) -
                (v : ℂ) * (Complex.exp (Complex.I * (θ (x + 1) : ℂ)) *
                  Complex.exp (Complex.I * (bx : ℂ))) := by rw [hid]; ring
        _ = ((v : ℂ) * Complex.exp (Complex.I * (θ (x + 1) : ℂ))) *
              (1 - Complex.exp (Complex.I * (bx : ℂ))) := by ring
    change ‖(v : ℂ) * Complex.exp (Complex.I * (θ (x + 1) : ℂ)) -
        Complex.exp (Complex.I * (A x : ℂ)) * ((v : ℂ) * Complex.exp (Complex.I * (θ x : ℂ)))‖ ^ 2 =
      4 * v ^ 2 * Real.sin (bx / 2) ^ 2
    rw [hdiff_id, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hv.le, hphase, mul_one,
      mul_pow, norm_one_sub_exp_I_sq]
    ring

/-- **Mechanizm Higgsa w dublecie elektrosłabym `SU(2)`:**
każdy punkt próżni `‖z₁‖² + ‖z₂‖² = v²` (`v > 0`) zostaje obrócony jawnym elementem `SU(2)`
do cechowania unitarnego `(0, v)` (pochłonięcie wszystkich 3 modów Goldstone'a na `S³`). -/
theorem mechanizm_higgsa_dublet_su2_cechowanie_unitarne
    (z₁ z₂ : ℂ) (v : ℝ) (hv : 0 < v) (hnorm : ‖z₁‖ ^ 2 + ‖z₂‖ ^ 2 = v ^ 2) :
    let a : ℂ := z₂ / (v : ℂ)
    let b : ℂ := star z₁ / (v : ℂ)
    ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1 ∧ akcjaSU2 a b (z₁, z₂) = (0, (v : ℂ)) := by
  dsimp only
  have hv_ne : (v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hv.ne'
  refine ⟨?_, ?_⟩
  · rw [norm_div, norm_div, Complex.norm_real, Real.norm_of_nonneg hv.le, norm_star, div_pow, div_pow,
      ← add_div, add_comm, hnorm, div_self (sq_pos_of_pos hv).ne']
  · dsimp [akcjaSU2]
    have hns1 : z₁ * star z₁ = (‖z₁‖ : ℂ) ^ 2 := by
      rw [mul_star_self_C z₁, Complex.ofReal_pow]
    have hns2 : z₂ * star z₂ = (‖z₂‖ : ℂ) ^ 2 := by
      rw [mul_star_self_C z₂, Complex.ofReal_pow]
    have hs_v : (starRingEnd ℂ) (v : ℂ) = (v : ℂ) := Complex.conj_ofReal v
    have h_a_star : (starRingEnd ℂ) (z₂ / (v : ℂ)) = (starRingEnd ℂ) z₂ / (v : ℂ) := by
      rw [map_div₀, hs_v]
    have h_b_star : (starRingEnd ℂ) ((starRingEnd ℂ) z₁ / (v : ℂ)) = z₁ / (v : ℂ) := by
      rw [map_div₀, hs_v, Complex.conj_conj]
    rw [Prod.mk.injEq]
    refine ⟨?_, ?_⟩
    · rw [h_b_star]
      field_simp [hv_ne]
      ring
    · rw [h_a_star]
      field_simp [hv_ne]
      calc
        (starRingEnd ℂ) z₁ * z₁ + (starRingEnd ℂ) z₂ * z₂
            = z₁ * star z₁ + z₂ * star z₂ := by
              change star z₁ * z₁ + star z₂ * z₂ = z₁ * star z₁ + z₂ * star z₂
              ring
        _ = (‖z₁‖ : ℂ) ^ 2 + (‖z₂‖ : ℂ) ^ 2 := by rw [hns1, hns2]
        _ = ((‖z₁‖ ^ 2 + ‖z₂‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
        _ = (v : ℂ) ^ 2 := by rw [hnorm]; push_cast; ring

/-- **Połówkowy kwant strumienia Coopera `h/(2e)`, monopol Diraca i kwant przewodności Halla `e²/h`:**
1. Singletowy klin `detSpinor u v` podwaja ładunek `U(1)` (`2α`), dając okres strumienia `π n = h/(2e)`.
2. Sklejenie równikowe monopolu Diraca `exp(i · (2q g/ħ) · φ)` jest jednoznaczne `↔ 2 q g / ħ ∈ ℤ`.
3. Pompowanie Laughlina przy jednym kwancie `h/q` daje przewodność Halla równą `C · (q²/h)`. -/
theorem dirac_monopol_cooper_hall_kwantyzacja (q g_mag ħ Φ Δt : ℝ)
    (hq : q ≠ 0) (hħ : ħ ≠ 0) (hΔt : Δt ≠ 0) (u v : ℂ × ℂ) (α : ℝ) :
    let c := Complex.exp (Complex.I * α)
    detSpinor (c * u.1, c * u.2) (c * v.1, c * v.2) =
      Complex.exp (Complex.I * (2 * α)) * detSpinor u v ∧
    (Complex.exp (Complex.I * (2 * q * Φ / ħ)) = 1 ↔
      ∃ n : ℤ, Φ = (n : ℝ) * ((2 * Real.pi * ħ) / (2 * q))) ∧
    ((∀ φ : ℝ, Complex.exp (Complex.I * ((2 * q * g_mag / ħ) * (φ + 2 * Real.pi))) =
        Complex.exp (Complex.I * ((2 * q * g_mag / ħ) * φ))) ↔
      ∃ m : ℤ, 2 * q * g_mag / ħ = (m : ℝ)) ∧
    (∀ C : ℤ, let h_planck := 2 * Real.pi * ħ
              let V_y := (h_planck / q) / Δt
              let I_x := ((C : ℝ) * q) / Δt
              (I_x / V_y) / (q ^ 2 / h_planck) = (C : ℝ)) := by
  dsimp only
  have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hcc : Complex.exp (Complex.I * α) * Complex.exp (Complex.I * α) =
        Complex.exp (Complex.I * (2 * α)) := by
      rw [← Complex.exp_add]; congr 1; ring
    dsimp [detSpinor]
    linear_combination (u.1 * v.2 - u.2 * v.1) * hcc
  · rw [Complex.exp_eq_one_iff]
    constructor
    · rintro ⟨n, hn⟩
      refine ⟨n, ?_⟩
      have hcast : ((2 * q * Φ / ħ : ℝ) : ℂ) = 2 * (q : ℂ) * (Φ : ℂ) / (ħ : ℂ) := by
        push_cast; ring
      have hmul : Complex.I * ((2 * q * Φ / ħ : ℝ) : ℂ) =
          Complex.I * ((2 * Real.pi * (n : ℝ) : ℝ) : ℂ) := by
        rw [hcast, hn]; push_cast; ring
      have heq := Complex.ofReal_injective (mul_left_cancel₀ Complex.I_ne_zero hmul)
      field_simp [hq, hħ] at heq ⊢
      linarith
    · rintro ⟨n, hn⟩
      refine ⟨n, ?_⟩
      have hrew : (2 * q * Φ / ħ : ℝ) = (n : ℝ) * (2 * Real.pi) := by
        rw [hn]; field_simp [hq, hħ]
      have hc : Complex.I * (2 * (q : ℂ) * (Φ : ℂ) / (ħ : ℂ)) =
          Complex.I * ((2 * q * Φ / ħ : ℝ) : ℂ) := by push_cast; ring
      rw [hc, hrew]
      push_cast; ring
  · constructor
    · intro hall
      have h0 := hall 0
      simp only [Complex.ofReal_zero, zero_add, mul_zero, Complex.exp_zero, Complex.exp_eq_one_iff] at h0
      rcases h0 with ⟨m, hm⟩
      refine ⟨m, ?_⟩
      have hcast : (((2 * q * g_mag / ħ) * (2 * Real.pi) : ℝ) : ℂ) =
          (2 * (q : ℂ) * (g_mag : ℂ) / (ħ : ℂ)) * (2 * (Real.pi : ℂ)) := by
        push_cast; ring
      have hmul : Complex.I * (((2 * q * g_mag / ħ) * (2 * Real.pi) : ℝ) : ℂ) =
          Complex.I * ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) := by
        rw [hcast, hm]; push_cast; ring
      have heq := Complex.ofReal_injective (mul_left_cancel₀ Complex.I_ne_zero hmul)
      field_simp [hpi_ne] at heq ⊢
      linarith
    · rintro ⟨m, hm⟩ φ
      have heq_diff : Complex.I * ((2 * (q : ℂ) * (g_mag : ℂ) / (ħ : ℂ)) * ((φ : ℂ) + 2 * Real.pi)) =
          Complex.I * ((2 * (q : ℂ) * (g_mag : ℂ) / (ħ : ℂ)) * (φ : ℂ)) +
            (m : ℂ) * (2 * Real.pi * Complex.I) := by
        have h1 : ((2 * q * g_mag / ħ : ℝ) : ℂ) = (m : ℂ) := by exact_mod_cast hm
        calc Complex.I * ((2 * (q : ℂ) * (g_mag : ℂ) / (ħ : ℂ)) * ((φ : ℂ) + 2 * Real.pi))
            = Complex.I * ((2 * (q : ℂ) * (g_mag : ℂ) / (ħ : ℂ)) * (φ : ℂ)) +
                ((2 * q * g_mag / ħ : ℝ) : ℂ) * (2 * Real.pi * Complex.I) := by
              push_cast; ring
          _ = Complex.I * ((2 * (q : ℂ) * (g_mag : ℂ) / (ħ : ℂ)) * (φ : ℂ)) +
                (m : ℂ) * (2 * Real.pi * Complex.I) := by rw [h1]
      rw [heq_diff, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  · intro C
    field_simp [hq, hħ, hΔt, hpi_ne]

/-- **Pakiet krawędzi `E100`:** twierdzenie Kramersa (`T² = −I`), czynnik żyromagnetyczny
Pauliego–Diraca `g_s = 2` oraz widmo i chiralność hamiltonianu Diraca `H_D² = (p²+m²)I₄`. -/
theorem pakiet_kramers_pauli_dirac :
    (∀ (n : ℕ) (H J : MacierzC n), Unitarna J →
      (∀ φ : Fin n → ℂ, antyunitarnyT J (antyunitarnyT J φ) = fun i => -φ i) →
      (∀ φ : Fin n → ℂ, antyunitarnyT J (wektorDzialaj H φ) = wektorDzialaj H (antyunitarnyT J φ)) →
      ∀ (ψ : Fin n → ℂ), ∑ i : Fin n, ‖ψ i‖ ^ 2 ≠ 0 → ∀ E : ℝ,
      (wektorDzialaj H ψ = fun i => (E : ℂ) * ψ i) →
      iloczynSkalarnyC ψ (antyunitarnyT J ψ) = 0 ∧
      (∑ i : Fin n, ‖antyunitarnyT J ψ i‖ ^ 2) = (∑ i : Fin n, ‖ψ i‖ ^ 2) ∧
      (∑ i : Fin n, ‖antyunitarnyT J ψ i‖ ^ 2) ≠ 0 ∧
      wektorDzialaj H (antyunitarnyT J ψ) = fun i => (E : ℂ) * antyunitarnyT J ψ i) ∧
    (∀ (m : ℕ) (P1 P2 P3 B₁ B₂ B₃ : MacierzC m) (q : ℂ),
      subM (mulM P1 P2) (mulM P2 P1) = smulM (Complex.I * q) B₃ →
      subM (mulM P2 P3) (mulM P3 P2) = smulM (Complex.I * q) B₁ →
      subM (mulM P3 P1) (mulM P1 P3) = smulM (Complex.I * q) B₂ →
      let D : MacierzC (m + m) := blok2x2 P3 (subM P1 (smulM Complex.I P2)) (addM P1 (smulM Complex.I P2)) (smulM (-1) P3)
      let P_sq : MacierzC m := addM (addM (mulM P1 P1) (mulM P2 P2)) (mulM P3 P3)
      let zM : MacierzC m := fun _ _ => 0
      let S₁ : MacierzC (m + m) := blok2x2 zM (smulM (1 / 2) (idM m)) (smulM (1 / 2) (idM m)) zM
      let S₂ : MacierzC (m + m) := blok2x2 zM (smulM (-Complex.I / 2) (idM m)) (smulM (Complex.I / 2) (idM m)) zM
      let S₃ : MacierzC (m + m) := blok2x2 (smulM (1 / 2) (idM m)) zM zM (smulM (-1 / 2) (idM m))
      let SB_prod : MacierzC (m + m) :=
        addM (addM (mulM S₁ (blok2x2 B₁ zM zM B₁)) (mulM S₂ (blok2x2 B₂ zM zM B₂)))
          (mulM S₃ (blok2x2 B₃ zM zM B₃))
      mulM D D = subM (blok2x2 P_sq zM zM P_sq) (smulM (2 * q) SB_prod)) ∧
    (∀ (px py pz m : ℝ) (ψ : Fin 4 → ℂ), ∑ i : Fin 4, ‖ψ i‖ ^ 2 = 1 → ∀ E : ℝ,
      let H := hamiltonianDiraca px py pz m
      let γ5 := macierzGamma5
      dagM H = H ∧
      mulM H H = smulM ((px ^ 2 + py ^ 2 + pz ^ 2 + m ^ 2 : ℝ) : ℂ) (idM 4) ∧
      (m = 0 → komutatorM H γ5 = fun _ _ => 0) ∧
      (wektorDzialaj H ψ = (fun i => (E : ℂ) * ψ i) →
        E ^ 2 = px ^ 2 + py ^ 2 + pz ^ 2 + m ^ 2 ∧ m ^ 2 ≤ E ^ 2)) :=
  ⟨fun _ H J hJ hT2 hHT ψ hψ E heig =>
     twierdzenie_kramersa_degeneracja_widma H J hJ hT2 hHT ψ hψ E heig,
   fun _ P1 P2 P3 B₁ B₂ B₃ q h12 h23 h31 =>
     pauli_dirac_czynnik_zyromagnetyczny_dwa P1 P2 P3 B₁ B₂ B₃ q h12 h23 h31,
   fun px py pz m ψ hψ E => rownanie_diraca_kwadrat_widmo_i_chiralnosc px py pz m ψ hψ E⟩

/-- **Pakiet krawędzi `E101`:** cechowanie unitarne dubletu Higgsa `SU(2)`, kwantyzacja strumienia
Coopera `h/(2e)`, monopol Diraca `2qg/ħ ∈ ℤ` oraz kwantowy opór Halla w jednym typie Lean 4. -/
theorem pakiet_higgs_monopol_cooper_hall :
    (∀ (z₁ z₂ : ℂ) (v : ℝ), 0 < v → ‖z₁‖ ^ 2 + ‖z₂‖ ^ 2 = v ^ 2 →
      let a : ℂ := z₂ / (v : ℂ)
      let b : ℂ := star z₁ / (v : ℂ)
      ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1 ∧ akcjaSU2 a b (z₁, z₂) = (0, (v : ℂ))) ∧
    (∀ (q g_mag ħ Φ Δt : ℝ), q ≠ 0 → ħ ≠ 0 → Δt ≠ 0 → ∀ (u v : ℂ × ℂ) (α : ℝ),
      let c := Complex.exp (Complex.I * α)
      detSpinor (c * u.1, c * u.2) (c * v.1, c * v.2) =
        Complex.exp (Complex.I * (2 * α)) * detSpinor u v ∧
      (Complex.exp (Complex.I * (2 * q * Φ / ħ)) = 1 ↔
        ∃ n : ℤ, Φ = (n : ℝ) * ((2 * Real.pi * ħ) / (2 * q))) ∧
      ((∀ φ : ℝ, Complex.exp (Complex.I * ((2 * q * g_mag / ħ) * (φ + 2 * Real.pi))) =
          Complex.exp (Complex.I * ((2 * q * g_mag / ħ) * φ))) ↔
        ∃ m : ℤ, 2 * q * g_mag / ħ = (m : ℝ)) ∧
      (∀ C : ℤ, let h_planck := 2 * Real.pi * ħ
                let V_y := (h_planck / q) / Δt
                let I_x := ((C : ℝ) * q) / Δt
                (I_x / V_y) / (q ^ 2 / h_planck) = (C : ℝ))) :=
  ⟨fun z₁ z₂ v hv hn => mechanizm_higgsa_dublet_su2_cechowanie_unitarne z₁ z₂ v hv hn,
   fun q g ħ Φ Δt hq hħ hΔt u v α =>
     dirac_monopol_cooper_hall_kwantyzacja q g ħ Φ Δt hq hħ hΔt u v α⟩

end LekcjaModulo.FizykaStaleZjawiska
