/-
# Pętla Lean — partia 6, runda 1

Sprawdzacz Lean dla pozycji z `lean-przejscia/petla-pozycje.json` (partia 6: E-10, E-11, E-13,
E-16b, E-19, E-21, A-16, A-25, A-27, D-B.5, D-B.7, D-B.14b, D-B.15, D-B.21b, D-B.22b).
Nazwy twierdzeń: ID pozycji z podkreślnikami + `_petla` (plus nazwy z wypowiedzi naprawiacza).
Zasada 11: bez `Float`; kąty jako ułamki obrotu (okienko `[0, ½)` obrotu, start `k/2⁵³` obrotu),
arytmetyka dokładna. Bez `sorry`, `admit`, `axiom`, `native_decide`; na końcu `#print axioms`.

Korzysta z `Petla/P1.lean` (model rzutów, II_08_8_petla, I_02_10_petla, II_06_14_petla),
`Petla/P4.lean` (model `M_κ`, Kirchhoff z dowolnymi oporami) i `Czesc2.lean` (II_07_3).
-/
import LekcjaModulo.Czesc2
import LekcjaModulo.Petla.P1
import LekcjaModulo.Petla.P4
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic

set_option autoImplicit false

namespace LekcjaModulo.Petla.P6

/-! ## E-10 / E-19: przy niewymiernym tempie dokładnie `2n` układów `n` rzutów

Model z `P1`: `rzut α β k = [ułamek obrotu β + k·α leży w okienku [0, ½)]`,
`uklady α β n` = słowa `n` kolejnych rzutów, które się pojawiają. -/

section E10
open LekcjaModulo.Petla.P1

/-- okienko na pół tarczy w zapisie „półobrotów”: ułamek `< ½` ⇔ liczba pełnych półobrotów parzysta. -/
lemma pol (z : ℝ) : Int.fract z < 1 / 2 ↔ ⌊2 * z⌋ % 2 = 0 := by
  have h : ⌊2 * z⌋ = ⌊2 * Int.fract z⌋ + 2 * ⌊z⌋ := by
    rw [← Int.floor_add_intCast]; congr 1; rw [← Int.self_sub_floor]; push_cast; ring
  have h0 := Int.fract_nonneg z
  have h1 := Int.fract_lt_one z
  constructor
  · intro hz
    have : ⌊2 * Int.fract z⌋ = 0 := by
      rw [Int.floor_eq_iff]; constructor <;> push_cast <;> linarith
    omega
  · intro hz
    by_contra hz'
    push Not at hz'
    have : ⌊2 * Int.fract z⌋ = 1 := by
      rw [Int.floor_eq_iff]; constructor <;> push_cast <;> linarith
    omega

/-- gęstość orbity w niewymiernym tempie (tylko kroki naprzód, `i ∈ ℕ`): każdy łuk `(0, δ)`
za dowolnym punktem `γ` zostaje odwiedzony. Dowód: przybliżenie Dirichleta daje krok `K` z
przesunięciem `t = Kα − j`, `0 < |t| < δ`; wielokrotności `t` przechodzą przez łuk. -/
lemma gestosc (α γ δ : ℝ) (hα : Irrational α) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ i : ℕ, 0 < Int.fract (γ + i * α) ∧ Int.fract (γ + i * α) < δ := by
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  have hNpos : 0 < N := by
    have : (0 : ℝ) < N := lt_trans (by positivity) hN
    exact_mod_cast this
  obtain ⟨j, k, hk, -, hjk⟩ := Real.exists_int_int_abs_mul_sub_le α hNpos
  obtain ⟨K, rfl⟩ := Int.eq_ofNat_of_zero_le hk.le
  have hK : (0 : ℝ) < K := by exact_mod_cast hk
  set t := ((K : ℤ) : ℝ) * α - j with ht
  have htδ : |t| < δ := by
    refine lt_of_le_of_lt hjk ?_
    rw [div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ hδ] at hN
    have : δ * ((N : ℝ) + 1) = N * δ + δ := by ring
    linarith
  have ht0 : t ≠ 0 := by
    intro h0
    have : ((K : ℤ) : ℝ) * α = j := by linarith
    exact (hα.intCast_mul hk.ne').ne_int j this
  have key : ∀ m : ℕ, Int.fract (γ + ((m * K : ℕ) : ℝ) * α) = Int.fract (Int.fract γ + m * t) := by
    intro m
    have e : γ + ((m * K : ℕ) : ℝ) * α = (Int.fract γ + m * t) + ((⌊γ⌋ + m * j : ℤ) : ℝ) := by
      rw [← Int.self_sub_floor γ, ht]; push_cast; ring
    rw [e, Int.fract_add_intCast]
  have hg0 := Int.fract_nonneg γ
  have hg1 := Int.fract_lt_one γ
  rcases lt_or_gt_of_ne ht0 with hneg | hposi
  · -- t < 0: cofamy się o `s = −t`
    rw [abs_of_neg hneg] at htδ
    set x := (Int.fract γ + 1) / (-t) with hx
    have hx0 : 0 < x := div_pos (by linarith) (by linarith)
    have hC : 0 < ⌈x⌉₊ := Nat.ceil_pos.mpr hx0
    obtain ⟨m, hm⟩ : ∃ m, ⌈x⌉₊ = m + 1 := ⟨⌈x⌉₊ - 1, by omega⟩
    have hmR : ((⌈x⌉₊ : ℕ) : ℝ) = (m : ℝ) + 1 := by exact_mod_cast hm
    have h1 : x ≤ (m : ℝ) + 1 := hmR ▸ Nat.le_ceil x
    have h2 : (m : ℝ) + 1 < x + 1 := hmR ▸ Nat.ceil_lt_add_one hx0.le
    have h3 : (m : ℝ) * (-t) < Int.fract γ + 1 := by
      have : (m : ℝ) < x := by linarith
      rwa [hx, lt_div_iff₀ (by linarith)] at this
    have h4 : Int.fract γ + 1 ≤ ((m : ℝ) + 1) * (-t) := by
      rwa [hx, div_le_iff₀ (by linarith)] at h1
    refine ⟨m * K, ?_⟩
    rw [key m]
    have hf : Int.fract (Int.fract γ + m * t) = Int.fract γ + m * t + 1 := by
      rw [Int.fract_eq_iff]
      refine ⟨by nlinarith, by nlinarith, -1, by push_cast; ring⟩
    rw [hf]
    constructor <;> nlinarith
  · -- t > 0
    rw [abs_of_pos hposi] at htδ
    set x := (1 - Int.fract γ) / t with hx
    have hx0 : 0 ≤ x := div_nonneg (by linarith) hposi.le
    have h1 : ((⌊x⌋₊ : ℕ) : ℝ) ≤ x := Nat.floor_le hx0
    have h2 : x < ((⌊x⌋₊ : ℕ) : ℝ) + 1 := Nat.lt_floor_add_one x
    have h3 : ((⌊x⌋₊ : ℕ) : ℝ) * t ≤ 1 - Int.fract γ := by
      rwa [hx, le_div_iff₀ hposi] at h1
    have h4 : 1 - Int.fract γ < (((⌊x⌋₊ : ℕ) : ℝ) + 1) * t := by
      rwa [hx, div_lt_iff₀ hposi] at h2
    refine ⟨(⌊x⌋₊ + 1) * K, ?_⟩
    rw [key (⌊x⌋₊ + 1)]
    push_cast
    have hf : Int.fract (Int.fract γ + (((⌊x⌋₊ : ℕ) : ℝ) + 1) * t) =
        Int.fract γ + (((⌊x⌋₊ : ℕ) : ℝ) + 1) * t - 1 := by
      rw [Int.fract_eq_iff]
      refine ⟨by nlinarith, by nlinarith, 1, by push_cast; ring⟩
    rw [hf]
    constructor <;> nlinarith

/-- skończenie wiele dodatnich liczb ma wspólne dodatnie ograniczenie z dołu. -/
lemma exists_pos_le {ι : Type*} [Finite ι] (h : ι → ℝ) (hp : ∀ i, 0 < h i) :
    ∃ η > 0, η ≤ 1 ∧ ∀ i, η ≤ h i := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨1, one_pos, le_rfl, fun i => isEmptyElim i⟩
  · obtain ⟨i0, hi0⟩ := Finite.exists_min h
    exact ⟨min (h i0) 1, lt_min (hp i0) one_pos, min_le_right _ _,
      fun i => (min_le_left _ _).trans (hi0 i)⟩

/-- punkt cięcia współrzędnej `j` w półobrotach: ułamek `−2jα`. -/
noncomputable def sP (α : ℝ) (j : ℕ) : ℝ := Int.fract (-(2 * (j : ℝ) * α))
/-- całkowita poprawka: `2jα = cP − sP`. -/
noncomputable def cP (α : ℝ) (j : ℕ) : ℤ := -⌊-(2 * (j : ℝ) * α)⌋
/-- start wycelowany tuż za punkt cięcia `(j, e)` (e ∈ {0, 1}: która połowa tarczy). -/
noncomputable def gam (α β : ℝ) (j e : ℕ) : ℝ := β - (sP α j + e) / 2

lemma klucz (α β : ℝ) (j e i k : ℕ) :
    ⌊2 * (β + ((i + k : ℕ) : ℝ) * α)⌋ =
      ⌊sP α j - sP α k + 2 * Int.fract (gam α β j e + i * α)⌋ + e + cP α k +
        2 * ⌊gam α β j e + i * α⌋ := by
  have h1 : 2 * (k : ℝ) * α = (cP α k : ℝ) - sP α k := by
    unfold sP cP; rw [← Int.self_sub_floor]; push_cast; ring
  have hgam : gam α β j e = β - (sP α j + e) / 2 := rfl
  generalize hy : gam α β j e + i * α = y
  have e1 : 2 * (β + ((i + k : ℕ) : ℝ) * α) =
      (sP α j - sP α k + 2 * (y - ⌊y⌋)) + (((e : ℤ) + cP α k + 2 * ⌊y⌋ : ℤ) : ℝ) := by
    rw [hgam] at hy
    push_cast
    linear_combination h1 + 2 * hy
  rw [← Int.self_sub_floor y, e1, Int.floor_add_intCast]
  ring

/-- **II-08.8, równość.** Przy niewymiernym tempie `α` i dowolnym starcie `β` wskazówka widziana
przez okienko na pół tarczy daje dokładnie `2n` różnych układów `n` kolejnych rzutów. -/
theorem II_08_8_rowno (α β : ℝ) (hα : Irrational α) (n : ℕ) (hn : 0 < n) :
    (uklady α β n).ncard = 2 * n := by
  classical
  refine le_antisymm (II_08_8_petla α β n hn) ?_
  have hs0 : ∀ j, 0 ≤ sP α j := fun j => Int.fract_nonneg _
  have hs1 : ∀ j, sP α j < 1 := fun j => Int.fract_lt_one _
  have hsinj : ∀ j j' : ℕ, sP α j = sP α j' → j = j' := by
    intro j j' h
    by_contra hne
    obtain ⟨z, hz⟩ := Int.fract_eq_fract.mp h
    have hm : (2 * (j' : ℤ) - 2 * (j : ℤ)) ≠ 0 := by omega
    apply (hα.intCast_mul hm).ne_int z
    push_cast; linarith
  obtain ⟨η, hη, hη1, hηle⟩ := exists_pos_le (ι := {p : Fin n × Fin n // p.1 ≠ p.2})
    (fun p => min (|sP α p.1.1 - sP α p.1.2|) (1 - |sP α p.1.1 - sP α p.1.2|)) (by
      rintro ⟨⟨j, j'⟩, hjj⟩
      dsimp only
      have hne : sP α j ≠ sP α j' := fun h => hjj (Fin.ext (hsinj _ _ h))
      have := hs0 j; have := hs1 j; have := hs0 j'; have := hs1 j'
      have hlt : |sP α j - sP α j'| < 1 := abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩
      exact lt_min (abs_pos.mpr (sub_ne_zero.mpr hne)) (by linarith))
  have hch : ∀ p : Fin n × Fin 2, ∃ i : ℕ,
      0 < Int.fract (gam α β p.1 p.2 + i * α) ∧ Int.fract (gam α β p.1 p.2 + i * α) < η / 2 :=
    fun p => gestosc α _ (η / 2) hα (by linarith) (by linarith)
  choose I hI using hch
  obtain ⟨FR, hFR⟩ : ∃ FR : Fin n × Fin 2 → ℝ,
      ∀ p, FR p = Int.fract (gam α β p.1 p.2 + I p * α) := ⟨_, fun _ => rfl⟩
  obtain ⟨MM, hMM⟩ : ∃ MM : Fin n × Fin 2 → ℤ,
      ∀ p, MM p = ⌊gam α β p.1 p.2 + I p * α⌋ := ⟨_, fun _ => rfl⟩
  let F : Fin n × Fin 2 → (Fin n → Bool) := fun p k => rzut α β (I p + k)
  have hpar : ∀ p (k : Fin n), (F p k = true ↔
      (⌊sP α p.1 - sP α k + 2 * FR p⌋ + ((p.2 : ℕ) : ℤ) + cP α k + 2 * MM p) % 2 = 0) := by
    intro p k
    simp only [F, rzut, decide_eq_true_eq]
    rw [pol, klucz α β p.1 p.2 (I p) k, hFR, hMM]
  have fl0 : ∀ x : ℝ, 0 ≤ x → x < 1 → ⌊x⌋ = 0 := fun x h0 h1 => by
    rw [Int.floor_eq_iff]; constructor <;> push_cast <;> linarith
  have flm : ∀ x : ℝ, -1 ≤ x → x < 0 → ⌊x⌋ = -1 := fun x h0 h1 => by
    rw [Int.floor_eq_iff]; constructor <;> push_cast <;> linarith
  have hinj : Function.Injective F := by
    rintro ⟨j, e⟩ ⟨j', e'⟩ hF
    have hk : ∀ k : Fin n, ((⌊sP α j - sP α k + 2 * FR (j, e)⌋ + ((e : ℕ) : ℤ) + cP α k +
        2 * MM (j, e)) % 2 = 0 ↔ (⌊sP α j' - sP α k + 2 * FR (j', e')⌋ + ((e' : ℕ) : ℤ) +
        cP α k + 2 * MM (j', e')) % 2 = 0) := by
      intro k
      have h1 := hpar (j, e) k
      have h2 := hpar (j', e') k
      dsimp only at h1 h2
      rw [← h1, ← h2, hF]
    have he := e.isLt
    have he' := e'.isLt
    have hf := hI (j, e)
    have hg := hI (j', e')
    rw [← hFR] at hf hg
    obtain ⟨f0, f1⟩ := hf
    obtain ⟨g0, g1⟩ := hg
    by_cases hjj : j = j'
    · subst hjj
      have h := hk j
      rw [sub_self, zero_add, fl0 _ (by linarith) (by linarith),
        fl0 _ (by linarith) (by linarith)] at h
      have : (e : ℕ) = e' := by omega
      rw [Fin.ext this]
    · exfalso
      have hgap := hηle ⟨(j, j'), hjj⟩
      dsimp only at hgap
      rw [le_min_iff] at hgap
      obtain ⟨ga, gb⟩ := hgap
      have hA := hk j
      have hB := hk j'
      rw [sub_self, zero_add, fl0 (2 * FR (j, e)) (by linarith) (by linarith)] at hA
      rw [sub_self, zero_add, fl0 (2 * FR (j', e')) (by linarith) (by linarith)] at hB
      rcases lt_trichotomy (sP α j) (sP α j') with hlt | heq | hgt
      · rw [abs_of_neg (by linarith)] at ga gb
        rw [fl0 (sP α j' - sP α j + 2 * FR (j', e')) (by linarith) (by linarith)] at hA
        rw [flm (sP α j - sP α j' + 2 * FR (j, e)) (by linarith) (by linarith)] at hB
        omega
      · exact hjj (Fin.ext (hsinj _ _ heq))
      · rw [abs_of_pos (by linarith)] at ga gb
        rw [flm (sP α j' - sP α j + 2 * FR (j', e')) (by linarith) (by linarith)] at hA
        rw [fl0 (sP α j - sP α j' + 2 * FR (j, e)) (by linarith) (by linarith)] at hB
        omega
  have hsub : ∀ p ∈ (Set.univ : Set (Fin n × Fin 2)), F p ∈ uklady α β n :=
    fun p _ => ⟨I p, fun k => rfl⟩
  have hle := Set.ncard_le_ncard_of_injOn F hsub hinj.injOn (Set.toFinite _)
  rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin] at hle
  omega

/-- **E-10 — pętla.** Obrót przez okienko na pół tarczy: przy każdym tempie najwyżej `2n`
układów `n` bitów, a przy niewymiernym tempie dokładnie `2n`. -/
theorem E_10_petla (n : ℕ) (hn : 0 < n) :
    (∀ α β : ℝ, (uklady α β n).ncard ≤ 2 * n) ∧
    (∀ α β : ℝ, Irrational α → (uklady α β n).ncard = 2 * n) :=
  ⟨fun α β => II_08_8_petla α β n hn, fun α β hα => II_08_8_rowno α β hα n hn⟩

theorem II_08_8_rowno_n8 (α β : ℝ) (hα : Irrational α) : (uklady α β 8).ncard = 16 :=
  II_08_8_rowno α β hα 8 (by norm_num)

/-- **E-19 — pętla.** Z 256 układów ośmiu rzutów obracająca się wskazówka daje najwyżej 16,
a przy niewymiernym tempie dokładnie 16. -/
theorem E_19_petla (α β : ℝ) :
    Fintype.card (Fin 8 → Bool) = 256 ∧ (uklady α β 8).ncard ≤ 16 ∧
    (Irrational α → (uklady α β 8).ncard = 16) :=
  ⟨by simp, II_08_8_petla_n8 α β, fun hα => II_08_8_rowno_n8 α β hα⟩

end E10

/-! ## E-21: brak sygnału (model `M_κ` przy κ = 0 oraz mechanika kwantowa) -/

section E21
open Matrix Kronecker

/-- w modelu `M_κ` z dodatku B przy `κ = 0` (waga historii nie zależy od ustawień) nie ma
sygnału przy żadnym źródle `p`. -/
theorem E_21_kappa0_petla (p : Fin 16 → ℚ) :
    (∀ x, P4.PA p 0 x false = P4.PA p 0 x true) ∧
    (∀ y, P4.PB p 0 false y = P4.PB p 0 true y) := by
  refine ⟨fun x => ?_, fun y => ?_⟩ <;> simp [P4.PA, P4.PB, P4.wg]

/-- **Brak sygnału w mechanice kwantowej** (wymiar skończony, dowolny stan `ρ`, dowolne
rozkłady jedynki `Σ A x = 1`, `Σ B y = 1`): rozkład wyników jednej strony nie zależy od
wyboru pomiaru drugiej strony. -/
theorem brak_sygnalu_MQ {m n X Y : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] [Fintype X] [Fintype Y]
    (ρ : Matrix (m × n) (m × n) ℂ) (A A' : X → Matrix m m ℂ) (B B' : Y → Matrix n n ℂ)
    (hA : ∑ x, A x = 1) (hA' : ∑ x, A' x = 1) (hB : ∑ y, B y = 1) (hB' : ∑ y, B' y = 1) :
    (∀ x, ∑ y, (ρ * (A x ⊗ₖ B y)).trace = ∑ y, (ρ * (A x ⊗ₖ B' y)).trace) ∧
    (∀ y, ∑ x, (ρ * (A x ⊗ₖ B y)).trace = ∑ x, (ρ * (A' x ⊗ₖ B y)).trace) := by
  have kR : ∀ (M : Matrix m m ℂ) (C : Y → Matrix n n ℂ), ∑ y, (ρ * (M ⊗ₖ C y)).trace =
      (ρ * (M ⊗ₖ ∑ y, C y)).trace := by
    intro M C
    have e : M ⊗ₖ ∑ y, C y = ∑ y, M ⊗ₖ C y := by
      ext ⟨i, j⟩ ⟨k, l⟩; simp [kroneckerMap_apply, Matrix.sum_apply, Finset.mul_sum]
    rw [e, Finset.mul_sum, trace_sum]
  have kL : ∀ (C : X → Matrix m m ℂ) (M : Matrix n n ℂ), ∑ x, (ρ * (C x ⊗ₖ M)).trace =
      (ρ * ((∑ x, C x) ⊗ₖ M)).trace := by
    intro C M
    have e : (∑ x, C x) ⊗ₖ M = ∑ x, C x ⊗ₖ M := by
      ext ⟨i, j⟩ ⟨k, l⟩; simp [kroneckerMap_apply, Matrix.sum_apply, Finset.sum_mul]
    rw [e, Finset.mul_sum, trace_sum]
  refine ⟨fun x => ?_, fun y => ?_⟩
  · rw [kR, kR, hB, hB']
  · rw [kL, kL, hA, hA']

/-- **E-21 — pętla** (część z modelu `M_κ`): źródło symetryczne chroni przed sygnałem
(PA = PB = ½), źródło 3 : 1 przy κ = ½ daje 11/20 albo 9/20 zależnie od przycisku Bartka,
a przy κ = 0 sygnału nie ma przy żadnym źródle. Część kwantowa: `brak_sygnalu_MQ`. -/
theorem E_21_petla :
    (∀ p : Fin 16 → ℚ, (∀ k, 0 < p k) → (∀ k, p (k + 8) = p k) →
      ∀ κ : ℚ, 0 ≤ κ → κ ≤ 1 → ∀ x y, P4.PA p κ x y = 1 / 2 ∧ P4.PB p κ x y = 1 / 2) ∧
    (P4.PA P4.krzywe (1 / 2) false false = 11 / 20 ∧
      P4.PA P4.krzywe (1 / 2) false true = 9 / 20) ∧
    (∀ p : Fin 16 → ℚ, (∀ x, P4.PA p 0 x false = P4.PA p 0 x true) ∧
      (∀ y, P4.PB p 0 false y = P4.PB p 0 true y)) :=
  ⟨P4.IV_14_20_petla.2.2.1, P4.IV_14_20_petla.2.2.2.1, E_21_kappa0_petla⟩

/-- źródło krzywe, κ = ½, Ania wciska 1: lampka Ani świeci plus z częstością 3/4 bez względu
na przycisk Bartka (liczniki na wagach całkowitych `wz`: 60/80). -/
lemma krzywe_A1 : P4.PA P4.krzywe (1 / 2) true false = 3 / 4 ∧
    P4.PA P4.krzywe (1 / 2) true true = 3 / 4 := by
  have h1 : (∑ k ∈ Finset.univ.filter (fun k => P4.lA true k = 1), P4.wz true false k) = 60 := by
    decide
  have h2 : (∑ k, P4.wz true false k) = 80 := by decide
  have h3 : (∑ k ∈ Finset.univ.filter (fun k => P4.lA true k = 1), P4.wz true true k) = 60 := by
    decide
  have h4 : (∑ k, P4.wz true true k) = 80 := by decide
  rw [P4.PA_krzywe, P4.PA_krzywe, h1, h2, h3, h4]; norm_num

/-- **E-21 — pętla, runda 2**: jak `E_21_petla`, z dopisanym przypadkiem przycisku Ani 1
(3/4 bez względu na Bartka). -/
theorem E_21_petla_r2 :
    (∀ p : Fin 16 → ℚ, (∀ k, 0 < p k) → (∀ k, p (k + 8) = p k) →
      ∀ κ : ℚ, 0 ≤ κ → κ ≤ 1 → ∀ x y, P4.PA p κ x y = 1 / 2 ∧ P4.PB p κ x y = 1 / 2) ∧
    (P4.PA P4.krzywe (1 / 2) false false = 11 / 20 ∧
      P4.PA P4.krzywe (1 / 2) false true = 9 / 20) ∧
    (P4.PA P4.krzywe (1 / 2) true false = 3 / 4 ∧
      P4.PA P4.krzywe (1 / 2) true true = 3 / 4) ∧
    (∀ p : Fin 16 → ℚ, (∀ x, P4.PA p 0 x false = P4.PA p 0 x true) ∧
      (∀ y, P4.PB p 0 false y = P4.PB p 0 true y)) :=
  ⟨P4.IV_14_20_petla.2.2.1, P4.IV_14_20_petla.2.2.2.1, krzywe_A1, E_21_kappa0_petla⟩

/-- źródło niesymetryczne bez sygnału (kontrprzykład do „wystarczy złamać symetrię”):
waga 2 wszędzie, tylko w punktach 14 i 15 waga 1 i 3. -/
def pNs : Fin 16 → ℚ := fun k => if k.val = 14 then 1 else if k.val = 15 then 3 else 2

/-- wagi całkowite: `2 · wg pNs ½ = wzN`. -/
def wzN (x y : Bool) (k : Fin 16) : ℤ :=
  (if k.val = 14 then 1 else if k.val = 15 then 3 else 2) * (2 + P4.sg x y * P4.lA x k * P4.lB y k)

lemma wg_pNs (x y : Bool) (k : Fin 16) : P4.wg pNs (1 / 2) x y k = (wzN x y k : ℚ) / 2 := by
  unfold P4.wg pNs wzN; split_ifs <;> push_cast <;> ring

/-- **E-21, granica zdania „wystarczy złamać symetrię”**: źródło `pNs` nie spełnia warunku
symetrii (`pNs 14 ≠ pNs 6`), a mimo to przy κ = ½ obie lampki świecą plus z częstością
dokładnie ½ przy każdej parze przycisków, więc sygnału nie ma. -/
theorem E_21_niesym_bez_sygnalu :
    pNs (6 + 8) ≠ pNs 6 ∧
      ∀ x y, P4.PA pNs (1 / 2) x y = 1 / 2 ∧ P4.PB pNs (1 / 2) x y = 1 / 2 := by
  refine ⟨by decide, fun x y => ?_⟩
  have hA : (∑ k ∈ Finset.univ.filter (fun k => P4.lA x k = 1), wzN x y k) = 40 := by
    revert x y; decide
  have hB : (∑ k ∈ Finset.univ.filter (fun k => P4.lB y k = 1), wzN x y k) = 40 := by
    revert x y; decide
  have hT : (∑ k, wzN x y k) = 80 := by revert x y; decide
  have eA : P4.PA pNs (1 / 2) x y = ((∑ k ∈ Finset.univ.filter (fun k => P4.lA x k = 1),
      wzN x y k : ℤ) : ℚ) / ((∑ k, wzN x y k : ℤ) : ℚ) := by
    simp only [P4.PA, wg_pNs, ← Finset.sum_div]; push_cast
    rw [div_div_div_cancel_right₀ (by norm_num : (2 : ℚ) ≠ 0)]
  have eB : P4.PB pNs (1 / 2) x y = ((∑ k ∈ Finset.univ.filter (fun k => P4.lB y k = 1),
      wzN x y k : ℤ) : ℚ) / ((∑ k, wzN x y k : ℤ) : ℚ) := by
    simp only [P4.PB, wg_pNs, ← Finset.sum_div]; push_cast
    rw [div_div_div_cancel_right₀ (by norm_num : (2 : ℚ) ≠ 0)]
  rw [eA, eB, hA, hB, hT]; norm_num

end E21

/-! ## A-16: odległość oporowa w sieci z dowolnymi oporami -/

section A16
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `φ` to potencjał jednostkowego prądu z `A` do `B` przy przewodnościach `c` (c = 1/opór). -/
def PotW (c : V → V → ℝ) (A B : V) (φ : V → ℝ) : Prop :=
  ∀ u, ∑ v, c u v * (φ u - φ v) = (if u = A then 1 else 0) - (if u = B then 1 else 0)

/-- zasada minimum: potencjał ma najmniejszą wartość w ujściu. -/
lemma potW_min (G : SimpleGraph V) (c : V → V → ℝ) (h0 : ∀ u v, 0 ≤ c u v)
    (hpos : ∀ u v, G.Adj u v → 0 < c u v) (hG : G.Connected) {A B : V} {φ : V → ℝ}
    (hφ : PotW c A B φ) (u : V) : φ B ≤ φ u := by
  obtain ⟨v0⟩ := hG.nonempty
  obtain ⟨u0, -, hu0⟩ := Finset.exists_min_image Finset.univ φ ⟨v0, Finset.mem_univ _⟩
  set m := φ u0
  have hmin : ∀ w, m ≤ φ w := fun w => hu0 w (Finset.mem_univ _)
  have krok : ∀ w, w ≠ B → φ w = m → ∀ w', G.Adj w w' → φ w' = m := by
    intro w hwB hw w' hadj
    have hL := hφ w
    simp only [hwB, ite_false, sub_zero] at hL
    have hnp : ∀ v ∈ (Finset.univ : Finset V), c w v * (φ w - φ v) ≤ 0 := by
      intro v _
      apply mul_nonpos_of_nonneg_of_nonpos (h0 w v)
      rw [hw]; linarith [hmin v]
    have hs0 : ∑ v, c w v * (φ w - φ v) = 0 := by
      apply le_antisymm (Finset.sum_nonpos hnp)
      rw [hL]; split_ifs <;> norm_num
    have h1 := (Finset.sum_eq_zero_iff_of_nonpos hnp).mp hs0 w' (Finset.mem_univ _)
    rcases mul_eq_zero.mp h1 with h | h
    · exact absurd h (hpos w w' hadj).ne'
    · linarith
  have hwalk : ∀ w w' (p : G.Walk w w'), w' = B → φ w = m → φ B = m := by
    intro w w' p
    induction p with
    | nil => intro h1 h2; rw [← h1]; exact h2
    | @cons a b c hab p ih =>
      intro hc ha
      by_cases haB : a = B
      · rw [← haB]; exact ha
      · exact ih hc (krok a haB ha b hab)
  obtain ⟨p⟩ := hG.preconnected u0 B
  rw [hwalk u0 B p rfl rfl]; exact hmin u

/-- **V-15.5 (dowolne opory).** Opór `R(A, B) = φ_A − φ_B` w spójnej sieci z dowolnymi
dodatnimi oporami jest dodatni dla `A ≠ B`, symetryczny i spełnia nierówność trójkąta. -/
theorem V_15_5_wagi (G : SimpleGraph V) (c : V → V → ℝ) (hs : ∀ u v, c u v = c v u)
    (h0 : ∀ u v, 0 ≤ c u v) (hpos : ∀ u v, G.Adj u v → 0 < c u v) (hG : G.Connected) :
    (∀ A B (φ : V → ℝ), A ≠ B → PotW c A B φ → 0 < φ A - φ B) ∧
    (∀ A B (φ ψ : V → ℝ), PotW c A B φ → PotW c B A ψ → φ A - φ B = ψ B - ψ A) ∧
    (∀ A B C (φ ψ χ : V → ℝ), PotW c A B φ → PotW c B C ψ → PotW c A C χ →
      χ A - χ C ≤ (φ A - φ B) + (ψ B - ψ C)) := by
  obtain ⟨v0⟩ := hG.nonempty
  have uniq := (P4.V_15_4_wagi_petla G c hs h0 hpos hG v0 v0 0).2.1
  refine ⟨?_, ?_, ?_⟩
  · intro A B φ hAB hφ
    by_contra hle
    push Not at hle
    have hE : 2 * ∑ u, φ u * ∑ v, c u v * (φ u - φ v) =
        ∑ u, ∑ v, c u v * (φ u - φ v) ^ 2 := P4.energia_LcW c hs φ
    have hdot : ∑ u, φ u * ∑ v, c u v * (φ u - φ v) = φ A - φ B := by
      unfold PotW at hφ
      simp only [hφ]
      simp [mul_sub, Finset.sum_sub_distrib]
    rw [hdot] at hE
    have hnn : ∀ u v, 0 ≤ c u v * (φ u - φ v) ^ 2 := fun u v => mul_nonneg (h0 u v) (sq_nonneg _)
    have hsum0 : ∑ u, ∑ v, c u v * (φ u - φ v) ^ 2 = 0 := by
      apply le_antisymm _ (Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => hnn u v)
      linarith
    have hz : ∀ u v, c u v * (φ u - φ v) ^ 2 = 0 := by
      intro u v
      have hu := (Finset.sum_eq_zero_iff_of_nonneg (fun u _ => Finset.sum_nonneg
        (fun v _ => hnn u v))).mp hsum0 u (mem_univ _)
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun v _ => hnn u v)).mp hu v (mem_univ _)
    have hadj : ∀ u v, G.Adj u v → φ u = φ v := by
      intro u v huv
      rcases mul_eq_zero.mp (hz u v) with h | h
      · exact absurd h (hpos u v huv).ne'
      · have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h; linarith
    have hwalk : ∀ u w (p : G.Walk u w), φ u = φ w := by
      intro u w p
      induction p with
      | nil => rfl
      | cons hab _ ih => exact (hadj _ _ hab).trans ih
    have hconst : ∀ v, φ A = φ v := fun v => by
      obtain ⟨p⟩ := hG.preconnected A v; exact hwalk A v p
    have hA := hφ A
    have h0s : ∑ v, c A v * (φ A - φ v) = 0 :=
      Finset.sum_eq_zero fun v _ => by rw [hconst v]; ring
    simp [h0s, hAB] at hA
  · intro A B φ ψ hφ hψ
    obtain ⟨k, hk⟩ := uniq φ (fun w => -ψ w) (by
      intro u
      have : ∑ v, c u v * ((fun w => -ψ w) u - (fun w => -ψ w) v) =
          -∑ v, c u v * (ψ u - ψ v) := by
        rw [← Finset.sum_neg_distrib]; apply Finset.sum_congr rfl; intro v _; ring
      rw [this, hψ u, hφ u]; split_ifs <;> ring)
    have h1 := hk A
    have h2 := hk B
    linarith
  · intro A B C φ ψ χ hφ hψ hχ
    obtain ⟨k, hk⟩ := uniq χ (fun w => φ w + ψ w) (by
      intro u
      have : ∑ v, c u v * ((fun w => φ w + ψ w) u - (fun w => φ w + ψ w) v) =
          ∑ v, c u v * (φ u - φ v) + ∑ v, c u v * (ψ u - ψ v) := by
        rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro v _; ring
      rw [this, hφ u, hψ u, hχ u]; ring)
    have h1 := hk A
    have h2 := hk C
    have m1 := potW_min G c h0 hpos hG hφ C
    have hψ' : PotW c C B (fun w => -ψ w) := by
      intro u
      have : ∑ v, c u v * ((fun w => -ψ w) u - (fun w => -ψ w) v) =
          -∑ v, c u v * (ψ u - ψ v) := by
        rw [← Finset.sum_neg_distrib]; apply Finset.sum_congr rfl; intro v _; ring
      rw [this, hψ u]; ring
    have m2 := potW_min G c h0 hpos hG hψ' A
    linarith

/-- **A-16 — pętla.** Odległość oporowa w spójnej sieci z dowolnymi dodatnimi oporami:
potencjał jednostkowego prądu istnieje dla każdej pary węzłów (więc `R(A, B) = φ_A − φ_B` jest
określony; jednoznaczność z dokładnością do stałej: `P4.V_15_4_wagi_petla`), `R(A, A) = 0`,
`R(A, B) > 0` dla `A ≠ B`, `R(A, B) = R(B, A)` i nierówność trójkąta. -/
theorem A_16_petla (G : SimpleGraph V) (c : V → V → ℝ) (hs : ∀ u v, c u v = c v u)
    (h0 : ∀ u v, 0 ≤ c u v) (hpos : ∀ u v, G.Adj u v → 0 < c u v) (hG : G.Connected) :
    (∀ A B : V, ∃ φ : V → ℝ, PotW c A B φ) ∧
    (∀ A (φ : V → ℝ), PotW c A A φ → φ A - φ A = 0) ∧
    (∀ A B (φ : V → ℝ), A ≠ B → PotW c A B φ → 0 < φ A - φ B) ∧
    (∀ A B (φ ψ : V → ℝ), PotW c A B φ → PotW c B A ψ → φ A - φ B = ψ B - ψ A) ∧
    (∀ A B C (φ ψ χ : V → ℝ), PotW c A B φ → PotW c B C ψ → PotW c A C χ →
      χ A - χ C ≤ (φ A - φ B) + (ψ B - ψ C)) :=
  ⟨fun A B => (P4.V_15_4_wagi_petla G c hs h0 hpos hG A B 1).1, fun _ _ _ => sub_self _,
    V_15_5_wagi G c hs h0 hpos hG⟩

end A16

/-! ## D-B.22b: podwajanie startu `k/2⁵³` -/

section DB22b
open LekcjaModulo.Czesc2 (Okrag II_07_3 II_07_4)

theorem DB_22b :
    (∀ k : ℕ, 0 < k → k < 2 ^ 53 →
      (2 ^ (53 - padicValNat 2 k) : ℕ) • ((((k : ℝ) / 2 ^ 53 : ℝ)) : Okrag) = 0 ∧
      ∀ j < 53 - padicValNat 2 k, (2 ^ j : ℕ) • ((((k : ℝ) / 2 ^ 53 : ℝ)) : Okrag) ≠ 0) ∧
    (∀ k : ℕ, 0 < k → (padicValNat 2 k ≤ 3 ↔ ¬ 16 ∣ k)) ∧
    ((Finset.range (2 ^ 53)).filter (fun k => ¬ 16 ∣ k)).card = 2 ^ 53 - 2 ^ 49 := by
  refine ⟨?_, ?_, ?_⟩
  · intro k hk0 hk
    obtain ⟨v, hv⟩ : ∃ v, padicValNat 2 k = v := ⟨_, rfl⟩
    rw [hv]
    have hv' : v = multiplicity 2 k := by rw [← hv]; exact Nat.padicValNat_def
    have hdvd : 2 ^ v ∣ k := by rw [hv']; exact pow_multiplicity_dvd 2 k
    obtain ⟨m, hm⟩ := hdvd
    have hmodd : Odd m := by
      rcases Nat.even_or_odd m with ⟨r, hr⟩ | h
      · exfalso
        have h2 : 2 ^ (v + 1) ∣ k := ⟨r, by rw [hm, hr, pow_succ]; ring⟩
        rw [Nat.pow_dvd_iff_le_multiplicity (by norm_num) hk0.ne', ← hv'] at h2
        omega
      · exact h
    have hvlt : v < 53 := by
      have h1 : 2 ^ v ≤ k := Nat.le_of_dvd hk0 ⟨m, hm⟩
      by_contra hcon
      push Not at hcon
      have : 2 ^ 53 ≤ 2 ^ v := Nat.pow_le_pow_right (by norm_num) hcon
      omega
    have hmz : Odd (m : ℤ) := by
      obtain ⟨r, hr⟩ := hmodd; exact ⟨r, by rw [hr]; push_cast; ring⟩
    have e : ((k : ℝ) / 2 ^ 53 : ℝ) = ((m : ℤ) : ℝ) / 2 ^ (53 - v) := by
      have h53 : (2 : ℝ) ^ 53 = 2 ^ v * 2 ^ (53 - v) := by rw [← pow_add]; congr 1; omega
      rw [hm, h53]; push_cast
      exact mul_div_mul_left _ _ (by positivity)
    rw [e]
    exact II_07_3 (m : ℤ) (53 - v) hmz
  · intro k hk0
    have key := Nat.pow_dvd_iff_le_multiplicity (p := 2) (k := 4) (n := k) (by norm_num) hk0.ne'
    rw [Nat.padicValNat_def]
    rw [show (2 : ℕ) ^ 4 = 16 by norm_num] at key
    constructor
    · intro h hd; have := key.mp hd; omega
    · intro h; by_contra h'; push Not at h'; exact h (key.mpr h')
  · have hm : ∀ m : ℕ, ((Finset.range (16 * m)).filter (fun k => 16 ∣ k)).card = m := by
      intro m
      have : (Finset.range (16 * m)).filter (fun k => 16 ∣ k) =
          (Finset.range m).image (fun a => 16 * a) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
        constructor
        · rintro ⟨hx, a, rfl⟩; exact ⟨a, by omega, rfl⟩
        · rintro ⟨a, ha, rfl⟩; exact ⟨by omega, dvd_mul_right 16 a⟩
      rw [this, Finset.card_image_of_injective _ (fun a b h => Nat.eq_of_mul_eq_mul_left
        (by norm_num) h), Finset.card_range]
    -- uwaga: liczymy dla ogólnego `m` (konkretne `range (2⁵³)` w kroku pośrednim zmusza jądro
    -- do rozwijania listy), a dopiero na końcu podstawiamy `2⁵³ = 16 · 2⁴⁹`.
    have key : ∀ m : ℕ, ((Finset.range (16 * m)).filter (fun k => ¬ 16 ∣ k)).card = 16 * m - m := by
      intro m
      have h := Finset.card_filter_add_card_filter_not (s := Finset.range (16 * m))
        (fun k => 16 ∣ k)
      rw [hm, Finset.card_range] at h
      omega
    rw [show (2 : ℕ) ^ 53 = 16 * 2 ^ 49 by norm_num, key]

/-- **D-B.22b — pętla.** Podwajanie fazy: start 0,1 w zapisie maszyny (`k/2⁵⁵`) daje zero
dokładnie po 55 krokach; każdy start z typowego generatora (`k/2⁵³` obrotu) daje zero najpóźniej
po 53 krokach, dokładnie po `53 − (liczba końcowych zer k)`; starty z wynikiem 50–53 to dokładnie
`2⁵³ − 2⁴⁹` spośród `2⁵³`, czyli 15 na 16. -/
theorem D_B_22b_petla :
    ((2 ^ 55 : ℕ) • ((((3602879701896397 : ℤ) : ℝ) / 2 ^ 55 : ℝ) : Okrag) = 0 ∧
      ∀ j < 55, (2 ^ j : ℕ) • ((((3602879701896397 : ℤ) : ℝ) / 2 ^ 55 : ℝ) : Okrag) ≠ 0) ∧
    (∀ k : ℤ, (2 ^ 53 : ℕ) • (((k : ℝ) / 2 ^ 53 : ℝ) : Okrag) = 0) ∧
    (∀ k : ℕ, 0 < k → k < 2 ^ 53 →
      (2 ^ (53 - padicValNat 2 k) : ℕ) • ((((k : ℝ) / 2 ^ 53 : ℝ)) : Okrag) = 0 ∧
      ∀ j < 53 - padicValNat 2 k, (2 ^ j : ℕ) • ((((k : ℝ) / 2 ^ 53 : ℝ)) : Okrag) ≠ 0) ∧
    ((Finset.range (2 ^ 53)).filter (fun k => 0 < k ∧ 50 ≤ 53 - padicValNat 2 k)).card * 16 =
      2 ^ 53 * 15 := by
  refine ⟨II_07_4.2.2.2.2.2.1, II_07_4.2.2.2.2.2.2, DB_22b.1, ?_⟩
  have hf : (Finset.range (2 ^ 53)).filter (fun k => 0 < k ∧ 50 ≤ 53 - padicValNat 2 k) =
      (Finset.range (2 ^ 53)).filter (fun k => ¬ 16 ∣ k) := by
    apply Finset.filter_congr
    intro k _
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · have := DB_22b.2.1 k hk
      constructor
      · rintro ⟨-, h⟩; exact this.mp (by omega)
      · intro h; exact ⟨hk, by have := this.mpr h; omega⟩
  rw [hf, DB_22b.2.2]
  norm_num

end DB22b

/-! ## D-B.5 i D-B.21b: już w `P1` (przeniesione pod nazwą pozycji) -/

/-- **D-B.5 — pętla** (= I_02_10_petla): wzór włączeń i wyłączeń na liczbę odstępów długości `g`
w kole `W = ∏ ps` dla każdego koła i każdego `g ≥ 1`. -/
theorem D_B_5_petla (ps : Finset ℕ) (hps : ∀ p ∈ ps, p.Prime) (g : ℕ) (hg : 0 < g) :
    (P1.Mbezp (∏ p ∈ ps, p) g : ℤ) = P1.Mwzor ps g :=
  P1.I_02_10_petla ps hps g hg

/-- przykład spod tabeli: koło 30, `g = 2`: trzy odstępy (11–13, 17–19, 29–31), i tyle samo daje
wzór `(2 − 1)(3 − 2)(5 − 2) = 3`. -/
theorem D_B_5_przyklad_petla : P1.Mbezp (2 * 3 * 5) 2 = 3 ∧ P1.Mwzor {2, 3, 5} 2 = 3 := by
  decide

/-- **D-B.21b — pętla** (= II_06_14_petla): mieszanie bitów MT19937 jest odwracalne, a 624 kolejne
liczby wyznaczają wszystkie następne. -/
theorem D_B_21b_petla :
    Function.Injective P1.temper ∧
    ∀ x x' : ℕ → BitVec 32, P1.jestMT x → P1.jestMT x' → ∀ j,
      (∀ i < 624, P1.temper (x (j + i)) = P1.temper (x' (j + i))) →
      ∀ k ≥ j, P1.temper (x k) = P1.temper (x' k) :=
  P1.II_06_14_petla

/-! ## E-21, runda 3: które źródła niesymetryczne milczą -/
section E21r3

/-- wagi całkowite źródła `q` przy κ = ½ (pomnożone przez 2). -/
def wzQ (q : Fin 16 → ℤ) (x y : Bool) (k : Fin 16) : ℤ :=
  q k * (2 + P4.sg x y * P4.lA x k * P4.lB y k)

lemma PA_half_int (q : Fin 16 → ℤ) (x y : Bool) :
    P4.PA (fun k => (q k : ℚ)) (1 / 2) x y =
      ((∑ k ∈ Finset.univ.filter (fun k => P4.lA x k = 1), wzQ q x y k : ℤ) : ℚ) /
        ((∑ k, wzQ q x y k : ℤ) : ℚ) := by
  have h : ∀ k, P4.wg (fun k => (q k : ℚ)) (1 / 2) x y k = (wzQ q x y k : ℚ) / 2 := by
    intro k; unfold P4.wg wzQ; push_cast; ring
  simp only [P4.PA, h, ← Finset.sum_div]; push_cast
  rw [div_div_div_cancel_right₀ (by norm_num : (2 : ℚ) ≠ 0)]

lemma PB_half_int (q : Fin 16 → ℤ) (x y : Bool) :
    P4.PB (fun k => (q k : ℚ)) (1 / 2) x y =
      ((∑ k ∈ Finset.univ.filter (fun k => P4.lB y k = 1), wzQ q x y k : ℤ) : ℚ) /
        ((∑ k, wzQ q x y k : ℤ) : ℚ) := by
  have h : ∀ k, P4.wg (fun k => (q k : ℚ)) (1 / 2) x y k = (wzQ q x y k : ℚ) / 2 := by
    intro k; unfold P4.wg wzQ; push_cast; ring
  simp only [P4.PB, h, ← Finset.sum_div]; push_cast
  rw [div_div_div_cancel_right₀ (by norm_num : (2 : ℚ) ≠ 0)]

/-- źródło z wagami `a`, `b` w położeniach `i`, `i+1` (mod 16) i 2 w pozostałych. -/
def qPara (i : Fin 16) (a b : ℤ) : Fin 16 → ℤ :=
  fun k => if k = i then a else if k = i + 1 then b else 2

/-- **E-21, runda 3 — które pary sąsiednich położeń milczą.** Wagi 1 i 3 (w dowolnej
kolejności) w dwóch sąsiednich położeniach z tej samej ósmej części tarczy (położenia `2j`,
`2j+1`, czyli ukryte fazy `(4j+1)/32` i `(4j+3)/32` obrotu), 2 w pozostałych: przy κ = ½
obie lampki świecą plus z częstością dokładnie ½ przy każdej parze przycisków. -/
theorem E_21_para_w_osemce_petla :
    ∀ j : Fin 8, ∀ o : Bool, ∀ x y : Bool,
      P4.PA (fun k => (qPara ⟨2 * j.val, by omega⟩ (if o then 3 else 1) (if o then 1 else 3) k : ℚ))
        (1 / 2) x y = 1 / 2 ∧
      P4.PB (fun k => (qPara ⟨2 * j.val, by omega⟩ (if o then 3 else 1) (if o then 1 else 3) k : ℚ))
        (1 / 2) x y = 1 / 2 := by
  intro j o x y
  rw [PA_half_int, PB_half_int]
  have hA : (∑ k ∈ Finset.univ.filter (fun k => P4.lA x k = 1),
      wzQ (qPara ⟨2 * j.val, by omega⟩ (if o then 3 else 1) (if o then 1 else 3)) x y k) = 40 := by
    revert j o x y; decide
  have hB : (∑ k ∈ Finset.univ.filter (fun k => P4.lB y k = 1),
      wzQ (qPara ⟨2 * j.val, by omega⟩ (if o then 3 else 1) (if o then 1 else 3)) x y k) = 40 := by
    revert j o x y; decide
  have hT : (∑ k, wzQ (qPara ⟨2 * j.val, by omega⟩ (if o then 3 else 1) (if o then 1 else 3))
      x y k) = 80 := by
    revert j o x y; decide
  rw [hA, hB, hT]; norm_num

/-- **E-21, runda 3 — para sąsiednich położeń z dwóch różnych ósemek nadaje.** Wagi 1 i 3
w położeniach 1 i 2 (ukryte fazy 3/32 i 5/32 obrotu, po dwóch stronach granicy ⅛), 2 w
pozostałych, κ = ½: lampka Ani przy jej przycisku 0 świeci plus z częstością ½ albo 19/39,
zależnie od przycisku Bartka. -/
theorem E_21_para_przez_granice_petla :
    P4.PA (fun k => (qPara 1 1 3 k : ℚ)) (1 / 2) false false = 1 / 2 ∧
      P4.PA (fun k => (qPara 1 1 3 k : ℚ)) (1 / 2) false true = 19 / 39 := by
  rw [PA_half_int, PA_half_int]
  have h1 : (∑ k ∈ Finset.univ.filter (fun k => P4.lA false k = 1), wzQ (qPara 1 1 3) false false k) = 40 := by decide
  have h2 : (∑ k, wzQ (qPara 1 1 3) false false k) = 80 := by decide
  have h3 : (∑ k ∈ Finset.univ.filter (fun k => P4.lA false k = 1), wzQ (qPara 1 1 3) false true k) = 38 := by decide
  have h4 : (∑ k, wzQ (qPara 1 1 3) false true k) = 78 := by decide
  rw [h1, h2, h3, h4]; norm_num

end E21r3

end LekcjaModulo.Petla.P6

#print axioms LekcjaModulo.Petla.P6.II_08_8_rowno
#print axioms LekcjaModulo.Petla.P6.II_08_8_rowno_n8
#print axioms LekcjaModulo.Petla.P6.E_10_petla
#print axioms LekcjaModulo.Petla.P6.E_19_petla
#print axioms LekcjaModulo.Petla.P6.E_21_kappa0_petla
#print axioms LekcjaModulo.Petla.P6.brak_sygnalu_MQ
#print axioms LekcjaModulo.Petla.P6.E_21_petla
#print axioms LekcjaModulo.Petla.P6.E_21_petla_r2
#print axioms LekcjaModulo.Petla.P6.E_21_niesym_bez_sygnalu
#print axioms LekcjaModulo.Petla.P6.V_15_5_wagi
#print axioms LekcjaModulo.Petla.P6.A_16_petla
#print axioms LekcjaModulo.Petla.P6.DB_22b
#print axioms LekcjaModulo.Petla.P6.D_B_22b_petla
#print axioms LekcjaModulo.Petla.P6.D_B_5_petla
#print axioms LekcjaModulo.Petla.P6.D_B_5_przyklad_petla
#print axioms LekcjaModulo.Petla.P6.D_B_21b_petla
#print axioms LekcjaModulo.Petla.P6.E_21_para_w_osemce_petla
#print axioms LekcjaModulo.Petla.P6.E_21_para_przez_granice_petla
