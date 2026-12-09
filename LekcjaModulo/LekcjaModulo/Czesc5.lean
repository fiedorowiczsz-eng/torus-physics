/-
# „Lekcja modulo” — Część V „Świat z sieci” (szkic.md, linie 1323–1747)

Formalizacja przejść MAT / NUM / MODEL. Numeracja linii po dopisaniu 10 linii do prologu.
Mapa: `lean-przejscia/czesc-4-5-epilog-dodatki.md`. Bez `sorry`/`admit`/własnych aksjomatów.
-/
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Dirac
import Mathlib.Data.Complex.Basic

open Real MeasureTheory

namespace LekcjaModulo.Czesc5

/-! ## Drugi sen: komory, ścianki, piana (l. 1347–1349) -/

/-- **V-0.1** (l. 1347) „każdemu przydziel ten kawałek, który jest bliżej niego niż
jakiegokolwiek innego punktu. Wyjdą komory oddzielone prostymi ściankami.”

Udowodnione: (1) zbiór punktów bliższych `p` niż `q` to półpłaszczyzna wyznaczona nierównością
liniową (granica = prosta / hiperpłaszczyzna); (2) komórka Woronoja jest wypukła (część wspólna
półpłaszczyzn). Wierność: pełna, w dowolnej przestrzeni euklidesowej. -/
theorem V_0_1 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p q x : E) :
    (dist x p ≤ dist x q ↔ 2 * inner ℝ x (q - p) ≤ ‖q‖ ^ 2 - ‖p‖ ^ 2) := by
  rw [dist_eq_norm, dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
    norm_sub_sq_real, norm_sub_sq_real, inner_sub_right]
  constructor <;> intro h <;> linarith

theorem V_0_1b {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p : E) (S : Set E) :
    Convex ℝ {x | ∀ q ∈ S, dist x p ≤ dist x q} := by
  have : {x | ∀ q ∈ S, dist x p ≤ dist x q} =
      ⋂ q ∈ S, {x | 2 * inner ℝ x (q - p) ≤ ‖q‖ ^ 2 - ‖p‖ ^ 2} := by
    ext x; simp only [Set.mem_setOf_eq, Set.mem_iInter, V_0_1]
  rw [this]
  refine convex_iInter₂ fun q _ => convex_halfSpace_le ?_ _
  exact ⟨fun x y => by rw [inner_add_left]; ring, fun c x => by
    rw [real_inner_smul_left, smul_eq_mul]; ring⟩

/-- **V-0.2** (l. 1347) „Kartezjusz miał więc mój sen trzysta osiemdziesiąt lat przede mną”:
1644 + 380 = 2024 (sen autora z lat 2024–2025). -/
theorem V_0_2 : 1644 + 380 = 2024 := by norm_num

/-- **V-0.3** (l. 1349) „ścianki bąbelków spotykają się zawsze po trzy, pod kątem bliskim
120 stopni”.

MODEL (prawo Plateau): trzy ścianki o jednakowym napięciu ciągną węzeł wzdłuż jednostkowych
wektorów `u, v, w`; równowaga sił `u + v + w = 0`. Wtedy każda para tworzy kąt dokładnie
⅓ obrotu (`⟨u,v⟩ = −1/2`, kąt `= 2π/3`; odczyt: 120°). „Bliskim” w książce dotyczy prawdziwej piany. -/
theorem V_0_3 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (u v w : E)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (h : u + v + w = 0) :
    inner ℝ u v = -1 / 2 ∧ InnerProductGeometry.angle u v = 2 * π / 3 := by
  have e : u + v = -w := eq_neg_of_add_eq_zero_left h
  have h1 : ‖u + v‖ = 1 := by rw [e, norm_neg, hw]
  have h2 := norm_add_sq_real u v
  rw [h1, hu, hv] at h2
  have hi : inner ℝ u v = -1 / 2 := by linarith
  refine ⟨hi, ?_⟩
  unfold InnerProductGeometry.angle
  rw [hi, hu, hv, show (-1 / 2 : ℝ) / (1 * 1) = -(1 / 2) by norm_num, arccos_neg]
  have : arccos (1 / 2) = π / 3 := by
    rw [← cos_pi_div_three, arccos_cos (by positivity) (by linarith [pi_pos])]
  rw [this]; ring

/-! ## Rozdział 15. Czternaście kroków, dwa światy -/

/-- spacer po grafie: każdy kolejny węzeł jest sąsiadem poprzedniego. -/
def spacer {V : Type*} (adj : V → V → Bool) : V → List V → Bool
  | _, [] => true
  | a, b :: l => adj a b && spacer adj b l

/-- koniec spaceru. -/
def koniec {V : Type*} : V → List V → V
  | a, [] => a
  | _, b :: l => koniec b l

/-- Jeśli funkcja `f` rośnie o najwyżej 1 na każdym kroku, to spacer z `l.length` krokami
zwiększa ją najwyżej o `l.length`. (Dolne ograniczenie liczby kroków.) -/
theorem kroki_dolne {V : Type*} (adj : V → V → Bool) (f : V → ℤ)
    (hf : ∀ u v, adj u v = true → f v ≤ f u + 1) :
    ∀ (l : List V) (a : V), spacer adj a l = true → f (koniec a l) ≤ f a + l.length := by
  intro l
  induction l with
  | nil => intro a _; simp [koniec]
  | cons b l ih =>
    intro a h
    simp only [spacer, Bool.and_eq_true] at h
    have h1 := hf a b h.1
    have h2 := ih b h.2
    simp only [koniec, List.length_cons]
    push_cast
    linarith

/-- sąsiedztwo na szachownicy 8 × 8 (skrzyżowania `(0..7) × (0..7)`). -/
def adjK8 (u v : ℤ × ℤ) : Bool :=
  decide (0 ≤ v.1 ∧ v.1 ≤ 7 ∧ 0 ≤ v.2 ∧ v.2 ≤ 7) &&
  ((decide (v.1 = u.1 + 1) && decide (v.2 = u.2)) || (decide (v.1 + 1 = u.1) && decide (v.2 = u.2)) ||
   (decide (v.2 = u.2 + 1) && decide (v.1 = u.1)) || (decide (v.2 + 1 = u.2) && decide (v.1 = u.1)))

/-- **V-15.1** (l. 1377) „Najkrótsza droga też ma czternaście przecznic … Policzyłem: 3432
różne trasy”.

Udowodnione: (1) każda droga po szachownicy 8 × 8 z rogu `(0,0)` do rogu `(7,7)` ma co najmniej
14 kroków; (2) istnieje droga z 14 krokami; (3) `C(14,7) = 3432` — liczba sposobów wybrania,
które 7 z 14 kroków idą w prawo (każda najkrótsza droga to taki wybór; samej bijekcji nie
formalizujemy). -/
theorem V_15_1 :
    (∀ l : List (ℤ × ℤ), spacer adjK8 (0, 0) l = true → koniec (0, 0) l = (7, 7) → 14 ≤ l.length) ∧
    (∃ l : List (ℤ × ℤ), spacer adjK8 (0, 0) l = true ∧ koniec (0, 0) l = (7, 7) ∧ l.length = 14) ∧
    Nat.choose 14 7 = 3432 := by
  refine ⟨?_, ?_, by decide⟩
  · intro l hl hk
    have := kroki_dolne adjK8 (fun p => p.1 + p.2) (by
      intro u v h
      simp only [adjK8, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
      omega) l (0, 0) hl
    rw [hk] at this
    simp at this
    omega
  · refine ⟨[(1,0),(2,0),(3,0),(4,0),(5,0),(6,0),(7,0),(7,1),(7,2),(7,3),(7,4),(7,5),(7,6),(7,7)],
      by decide, by decide, by decide⟩

/-- sąsiedztwo w kracie 5 × 5 × 5. -/
def adjK5 (u v : ℤ × ℤ × ℤ) : Bool :=
  decide (0 ≤ v.1 ∧ v.1 ≤ 4 ∧ 0 ≤ v.2.1 ∧ v.2.1 ≤ 4 ∧ 0 ≤ v.2.2 ∧ v.2.2 ≤ 4) &&
  decide ((v.1 - u.1) + (v.2.1 - u.2.1) + (v.2.2 - u.2.2) ≤ 1 ∧
    ((v.1 = u.1 ∧ v.2.1 = u.2.1) ∨ (v.1 = u.1 ∧ v.2.2 = u.2.2) ∨ (v.2.1 = u.2.1 ∧ v.2.2 = u.2.2)))

/-- **V-15.7c** (l. 1419) „Krata przestrzenna pięć na pięć na pięć, od rogu do rogu: 12 kroków”
— dolne ograniczenie 12 i droga z 12 krokami. -/
theorem V_15_7c_kroki :
    (∀ l, spacer adjK5 (0, 0, 0) l = true → koniec (0, 0, 0) l = (4, 4, 4) → 12 ≤ l.length) ∧
    (∃ l, spacer adjK5 (0, 0, 0) l = true ∧ koniec (0, 0, 0) l = (4, 4, 4) ∧ l.length = 12) := by
  refine ⟨?_, ?_⟩
  · intro l hl hk
    have := kroki_dolne adjK5 (fun p => p.1 + p.2.1 + p.2.2) (by
      intro u v h
      simp only [adjK5, Bool.and_eq_true, decide_eq_true_eq] at h
      omega) l (0, 0, 0) hl
    rw [hk] at this
    simp at this
    omega
  · exact ⟨[(1,0,0),(2,0,0),(3,0,0),(4,0,0),(4,1,0),(4,2,0),(4,3,0),(4,4,0),(4,4,1),(4,4,2),
      (4,4,3),(4,4,4)], by decide, by decide, by decide⟩

/-- sąsiedztwo w pierścieniu 64 węzłów. -/
def adjP64 (u v : ℕ) : Bool := decide (u < 64 ∧ v < 64 ∧ (v = (u + 1) % 64 ∨ u = (v + 1) % 64))

/-- **V-15.7b** (l. 1417) „Pierścień z 64 węzłów, punkty naprzeciw siebie: 32 kroki”. -/
theorem V_15_7b_kroki :
    ∀ l, spacer adjP64 0 l = true → koniec 0 l = 32 → 32 ≤ l.length := by
  intro l hl hk
  have := kroki_dolne adjP64 (fun u => (min u (64 - u) : ℕ)) (by
    intro u v h
    simp only [adjP64, decide_eq_true_eq] at h
    omega) l 0 hl
  rw [hk] at this
  simp at this
  omega

/-- **V-15.3** (l. 1389) „Gdy ogniw jest dwa razy więcej, końce trzyma się dwa razy słabiej …
opory w szeregu się dodają.”

MODEL: łańcuch `n` sprężynek (ścieżka), energia `½ Σ (ψᵢ − ψᵢ₊₁)²`. Udowodnione dla każdego
`n ≥ 1`: przy różnicy `Δ` między końcami minimalna energia to dokładnie `Δ²/(2n)` (nierówność
Czebyszewa/Cauchy’ego–Schwarza, Mathlib `sq_sum_le_card_mul_sum_sq`, plus układ liniowy, który
ją osiąga). Opór łańcucha = `n`, czyli opory się dodają. -/
theorem V_15_3 (n : ℕ) (hn : 0 < n) :
    (∀ ψ : ℕ → ℝ, (ψ 0 - ψ n) ^ 2 / (2 * n) ≤ ∑ i ∈ Finset.range n, (ψ i - ψ (i + 1)) ^ 2 / 2) ∧
    (∀ Δ : ℝ, ∃ ψ : ℕ → ℝ, ψ 0 - ψ n = Δ ∧
      ∑ i ∈ Finset.range n, (ψ i - ψ (i + 1)) ^ 2 / 2 = Δ ^ 2 / (2 * n)) := by
  have tele : ∀ (f : ℕ → ℝ) (m : ℕ), ∑ i ∈ Finset.range m, (f i - f (i + 1)) = f 0 - f m := by
    intro f m
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, ih]; ring
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  constructor
  · intro ψ
    have cs := sq_sum_le_card_mul_sum_sq (s := Finset.range n) (f := fun i => ψ i - ψ (i + 1))
    simp only [Finset.card_range] at cs
    rw [tele] at cs
    rw [← Finset.sum_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  · intro Δ
    refine ⟨fun i => -Δ * i / n, ?_, ?_⟩
    · field_simp; ring
    · have : ∀ i ∈ Finset.range n, (-Δ * (i : ℕ) / n - -Δ * ((i + 1 : ℕ) : ℝ) / n) ^ 2 / 2
          = Δ ^ 2 / (2 * n ^ 2) := by
        intro i _; push_cast; field_simp; ring
      rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      field_simp
      try ring

/-! ### Kirchhoff i opór, który jest odległością -/

section Siec
variable {R : Type*} [CommRing R]

/-- wypływ prądu z węzła `u` (laplasjan sieci o krawędziach `E`, przewodność 1). -/
def lap (E : List (ℕ × ℕ)) (φ : ℕ → R) (u : ℕ) : R :=
  (E.map fun e => (if e.1 = u then φ e.1 - φ e.2 else 0) + (if e.2 = u then φ e.2 - φ e.1 else 0)).sum

/-- forma mieszana `Σ_e (φ_a − φ_b)(h_a − h_b)`. -/
def krzyz (E : List (ℕ × ℕ)) (φ h : ℕ → R) : R :=
  (E.map fun e => (φ e.1 - φ e.2) * (h e.1 - h e.2)).sum

end Siec

/-- energia sprężynek: `Σ_e (φ_a − φ_b)² / 2` (koszt kwadratowy w różnicy faz). -/
noncomputable def energia (E : List (ℕ × ℕ)) (φ : ℕ → ℝ) : ℝ :=
  (E.map fun e => (φ e.1 - φ e.2) ^ 2 / 2).sum

lemma suma_przez_czesci {R : Type*} [CommRing R] (E : List (ℕ × ℕ)) (n : ℕ)
    (hE : ∀ e ∈ E, e.1 < n ∧ e.2 < n) (φ h : ℕ → R) :
    krzyz E φ h = ∑ u ∈ Finset.range n, h u * lap E φ u := by
  induction E with
  | nil => simp [krzyz, lap]
  | cons e E ih =>
    have he := hE e List.mem_cons_self
    have ih' := ih (fun e' he' => hE e' (List.mem_cons_of_mem _ he'))
    simp only [krzyz, lap, List.map_cons, List.sum_cons] at ih' ⊢
    rw [ih']
    have key : ∑ u ∈ Finset.range n, h u * ((if e.1 = u then φ e.1 - φ e.2 else 0) +
        (if e.2 = u then φ e.2 - φ e.1 else 0) +
        (List.map (fun e => (if e.1 = u then φ e.1 - φ e.2 else 0) +
          (if e.2 = u then φ e.2 - φ e.1 else 0)) E).sum) =
        h e.1 * (φ e.1 - φ e.2) + h e.2 * (φ e.2 - φ e.1) +
        ∑ u ∈ Finset.range n, h u * (List.map (fun e => (if e.1 = u then φ e.1 - φ e.2 else 0) +
          (if e.2 = u then φ e.2 - φ e.1 else 0)) E).sum := by
      simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq,
        Finset.mem_range, he.1, he.2, if_true]
    rw [key]; ring

lemma energia_rozklad (E : List (ℕ × ℕ)) (φ h : ℕ → ℝ) (c : ℝ) :
    energia E (fun u => c * φ u + h u) = c ^ 2 * energia E φ + c * krzyz E φ h + energia E h := by
  induction E with
  | nil => simp [energia, krzyz]
  | cons e E ih =>
    simp only [energia, krzyz, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]; ring

lemma energia_krzyz (E : List (ℕ × ℕ)) (φ : ℕ → ℝ) : energia E φ = krzyz E φ φ / 2 := by
  induction E with
  | nil => simp [energia, krzyz]
  | cons e E ih =>
    simp only [energia, krzyz, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]; ring

lemma energia_nieujemna (E : List (ℕ × ℕ)) (φ : ℕ → ℝ) : 0 ≤ energia E φ := by
  apply List.sum_nonneg
  intro x hx
  obtain ⟨e, _, rfl⟩ := List.mem_map.mp hx
  positivity

/-- „`R` jest oporem między `A` i `B`” w znaczeniu z l. 1403: najtańsze ułożenie faz przy
różnicy `Δ` kosztuje dokładnie `Δ²/(2R)`. -/
def JestOporem (E : List (ℕ × ℕ)) (A B : ℕ) (R : ℝ) : Prop :=
  (∀ ψ : ℕ → ℝ, (ψ A - ψ B) ^ 2 / (2 * R) ≤ energia E ψ) ∧
  (∀ Δ : ℝ, ∃ ψ : ℕ → ℝ, ψ A - ψ B = Δ ∧ energia E ψ = Δ ^ 2 / (2 * R))

/-- **V-15.5** (l. 1401–1407) „Ustaw różnicę faz między A i B i pozwól całej reszcie sieci
ułożyć się najtaniej … Okazuje się, że dokładnie tyle: E_min = (różnica faz)²/(2 R_AB)”.

Twierdzenie (zasada Dirichleta / Thomsona) dla DOWOLNEJ skończonej sieci: jeśli potencjały `φ`
spełniają prawa Kirchhoffa przy prądzie `D` wpychanym w `A` i wyjmowanym w `B`
(`lap φ = D·(δ_A − δ_B)`), a `R = (φ_A − φ_B)/D` to opór z definicji „napięcie/prąd”, to
`R` jest oporem w sensie energii: `E_min = Δ²/(2R)`. Nie występuje tu torus — tylko koszt
kwadratowy (to też jest treść l. 1409). Istnienia rozwiązania praw Kirchhoffa nie dowodzimy
ogólnie; dla konkretnych sieci podajemy je jawnie (certyfikaty niżej). -/
theorem V_15_5 (E : List (ℕ × ℕ)) (n A B : ℕ) (hE : ∀ e ∈ E, e.1 < n ∧ e.2 < n)
    (hA : A < n) (hB : B < n) (hAB : A ≠ B) (φ : ℕ → ℝ) (D : ℝ) (hD : 0 < D)
    (hφ : ∀ u < n, lap E φ u = (if u = A then D else 0) + (if u = B then -D else 0))
    (hV : 0 < φ A - φ B) : JestOporem E A B ((φ A - φ B) / D) := by
  have hk : ∀ h : ℕ → ℝ, krzyz E φ h = D * (h A - h B) := by
    intro h
    rw [suma_przez_czesci E n hE]
    rw [Finset.sum_congr rfl (fun u hu => by rw [hφ u (Finset.mem_range.mp hu)])]
    simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_range, hA, hB, if_true]
    ring
  have hEφ : energia E φ = D * (φ A - φ B) / 2 := by rw [energia_krzyz, hk]
  set V := φ A - φ B with hVdef
  constructor
  · intro ψ
    set c := (ψ A - ψ B) / V
    obtain ⟨h, hh⟩ : ∃ h : ℕ → ℝ, ∀ u, h u = ψ u - c * φ u := ⟨_, fun u => rfl⟩
    have hψ : ψ = fun u => c * φ u + h u := funext fun u => by rw [hh]; ring
    have hAB0 : h A - h B = 0 := by
      rw [hh, hh]; simp only [c]; field_simp; ring
    have e1 : energia E ψ = c ^ 2 * (D * V / 2) + energia E h := by
      rw [hψ, energia_rozklad, hEφ, hk, hAB0]; ring
    have e2 : (ψ A - ψ B) ^ 2 / (2 * (V / D)) = c ^ 2 * (D * V / 2) := by
      simp only [c]; field_simp
      try ring
    rw [e2, e1]
    linarith [energia_nieujemna E h]
  · intro Δ
    refine ⟨fun u => (Δ / V) * φ u, ?_, ?_⟩
    · simp only; rw [← mul_sub, ← hVdef]; field_simp
    · have := energia_rozklad E φ (fun _ => 0) (Δ / V)
      simp only [add_zero] at this
      rw [this, hEφ, hk]
      have h0 : energia E (fun _ => (0 : ℝ)) = 0 := by
        simp [energia]
      rw [h0]
      field_simp; ring

lemma lap_cast (E : List (ℕ × ℕ)) (φ : ℕ → ℤ) (u : ℕ) :
    lap E (fun v => (φ v : ℝ)) u = ((lap E φ u : ℤ) : ℝ) := by
  induction E with
  | nil => simp [lap]
  | cons e E ih =>
    simp only [lap, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    split_ifs <;> push_cast <;> ring

/-- Opór z całkowitego certyfikatu: potencjały całkowite spełniające prawa Kirchhoffa
(sprawdzane rachunkiem w jądrze Lean). -/
theorem opor_z_certyfikatu (E : List (ℕ × ℕ)) (n A B D : ℕ) (φ : List ℤ)
    (hE : ∀ e ∈ E, e.1 < n ∧ e.2 < n) (hA : A < n) (hB : B < n) (hAB : A ≠ B) (hD : 0 < D)
    (hφ : ∀ u < n, lap E (fun v => φ.getD v 0) u =
      (if u = A then (D : ℤ) else 0) + (if u = B then -(D : ℤ) else 0))
    (hV : 0 < φ.getD A 0 - φ.getD B 0) :
    JestOporem E A B (((φ.getD A 0 - φ.getD B 0 : ℤ) : ℝ) / D) := by
  have := V_15_5 E n A B hE hA hB hAB (fun v => ((φ.getD v 0 : ℤ) : ℝ)) D (by exact_mod_cast hD)
    (by
      intro u hu
      rw [lap_cast, hφ u hu]
      split_ifs <;> push_cast <;> ring)
    (by
      have : (0 : ℝ) < ((φ.getD A 0 - φ.getD B 0 : ℤ) : ℝ) := by exact_mod_cast hV
      push_cast at this ⊢; linarith)
  push_cast at this ⊢
  exact this

/-- krawędzie sieci `sciezka15` (15 węzłów, 14 krawędzi). -/
def E_sciezka15 : List (ℕ × ℕ) :=
  [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (6, 7), (7, 8), (8, 9), (9, 10), (10, 11), (11, 12), (12, 13), (13, 14)]

/-- potencjały-certyfikat dla `sciezka15` (prąd 1 wpływa w 0, wypływa w 14). -/
def phi_sciezka15 : List ℤ :=
  [14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0]

/-- krawędzie sieci `sciezka64` (64 węzłów, 63 krawędzi). -/
def E_sciezka64 : List (ℕ × ℕ) :=
  [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (6, 7), (7, 8), (8, 9), (9, 10), (10, 11), (11, 12), (12, 13), (13, 14), (14, 15), (15, 16), (16, 17), (17, 18), (18, 19), (19, 20), (20, 21), (21, 22), (22, 23), (23, 24), (24, 25), (25, 26), (26, 27), (27, 28), (28, 29), (29, 30), (30, 31), (31, 32), (32, 33), (33, 34), (34, 35), (35, 36), (36, 37), (37, 38), (38, 39), (39, 40), (40, 41), (41, 42), (42, 43), (43, 44), (44, 45), (45, 46), (46, 47), (47, 48), (48, 49), (49, 50), (50, 51), (51, 52), (52, 53), (53, 54), (54, 55), (55, 56), (56, 57), (57, 58), (58, 59), (59, 60), (60, 61), (61, 62), (62, 63)]

/-- potencjały-certyfikat dla `sciezka64` (prąd 1 wpływa w 0, wypływa w 63). -/
def phi_sciezka64 : List ℤ :=
  [63, 62, 61, 60, 59, 58, 57, 56, 55, 54, 53, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41, 40, 39, 38, 37, 36, 35, 34, 33, 32, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0]

/-- krawędzie sieci `pierscien64` (64 węzłów, 64 krawędzi). -/
def E_pierscien64 : List (ℕ × ℕ) :=
  [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (6, 7), (7, 8), (8, 9), (9, 10), (10, 11), (11, 12), (12, 13), (13, 14), (14, 15), (15, 16), (16, 17), (17, 18), (18, 19), (19, 20), (20, 21), (21, 22), (22, 23), (23, 24), (24, 25), (25, 26), (26, 27), (27, 28), (28, 29), (29, 30), (30, 31), (31, 32), (32, 33), (33, 34), (34, 35), (35, 36), (36, 37), (37, 38), (38, 39), (39, 40), (40, 41), (41, 42), (42, 43), (43, 44), (44, 45), (45, 46), (46, 47), (47, 48), (48, 49), (49, 50), (50, 51), (51, 52), (52, 53), (53, 54), (54, 55), (55, 56), (56, 57), (57, 58), (58, 59), (59, 60), (60, 61), (61, 62), (62, 63), (63, 0)]

/-- potencjały-certyfikat dla `pierscien64` (prąd 2 wpływa w 0, wypływa w 32). -/
def phi_pierscien64 : List ℤ :=
  [32, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31]

/-- krawędzie sieci `pierscien8` (8 węzłów, 8 krawędzi). -/
def E_pierscien8 : List (ℕ × ℕ) :=
  [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (6, 7), (7, 0)]

/-- potencjały-certyfikat dla `pierscien8` (prąd 2 wpływa w 0, wypływa w 4). -/
def phi_pierscien8 : List ℤ :=
  [4, 3, 2, 1, 0, 1, 2, 3]

/-- krawędzie sieci `theta` (11 węzłów, 12 krawędzi). -/
def E_theta : List (ℕ × ℕ) :=
  [(0, 2), (2, 3), (3, 4), (4, 1), (0, 5), (5, 6), (6, 7), (7, 1), (0, 8), (8, 9), (9, 10), (10, 1)]

/-- potencjały-certyfikat dla `theta` (prąd 3 wpływa w 0, wypływa w 1). -/
def phi_theta : List ℤ :=
  [4, 0, 3, 2, 1, 3, 2, 1, 3, 2, 1]

/-- krawędzie sieci `krata8` (64 węzłów, 112 krawędzi). -/
def E_krata8 : List (ℕ × ℕ) :=
  [(0, 1), (0, 8), (1, 2), (1, 9), (2, 3), (2, 10), (3, 4), (3, 11), (4, 5), (4, 12), (5, 6), (5, 13), (6, 7), (6, 14), (7, 15), (8, 9), (8, 16), (9, 10), (9, 17), (10, 11), (10, 18), (11, 12), (11, 19), (12, 13), (12, 20), (13, 14), (13, 21), (14, 15), (14, 22), (15, 23), (16, 17), (16, 24), (17, 18), (17, 25), (18, 19), (18, 26), (19, 20), (19, 27), (20, 21), (20, 28), (21, 22), (21, 29), (22, 23), (22, 30), (23, 31), (24, 25), (24, 32), (25, 26), (25, 33), (26, 27), (26, 34), (27, 28), (27, 35), (28, 29), (28, 36), (29, 30), (29, 37), (30, 31), (30, 38), (31, 39), (32, 33), (32, 40), (33, 34), (33, 41), (34, 35), (34, 42), (35, 36), (35, 43), (36, 37), (36, 44), (37, 38), (37, 45), (38, 39), (38, 46), (39, 47), (40, 41), (40, 48), (41, 42), (41, 49), (42, 43), (42, 50), (43, 44), (43, 51), (44, 45), (44, 52), (45, 46), (45, 53), (46, 47), (46, 54), (47, 55), (48, 49), (48, 56), (49, 50), (49, 57), (50, 51), (50, 58), (51, 52), (51, 59), (52, 53), (52, 60), (53, 54), (53, 61), (54, 55), (54, 62), (55, 63), (56, 57), (57, 58), (58, 59), (59, 60), (60, 61), (61, 62), (62, 63)]

/-- potencjały-certyfikat dla `krata8` (prąd 720322 wpływa w 0, wypływa w 63). -/
def phi_krata8 : List ℤ :=
  [1965742, 1605581, 1388569, 1240843, 1134403, 1058129, 1007957, 982871, 1605581, 1462432, 1319283, 1199557, 1104237, 1032027, 982871, 957785, 1388569, 1319283, 1226574, 1133865, 1050961, 982871, 933715, 907613, 1240843, 1199557, 1133865, 1058368, 982871, 914781, 861505, 831339, 1134403, 1104237, 1050961, 982871, 907374, 831877, 766185, 724899, 1058129, 1032027, 982871, 914781, 831877, 739168, 646459, 577173, 1007957, 982871, 933715, 861505, 766185, 646459, 503310, 360161, 982871, 957785, 907613, 831339, 724899, 577173, 360161, 0]

/-- krawędzie sieci `krata5x5x5` (125 węzłów, 300 krawędzi). -/
def E_krata5x5x5 : List (ℕ × ℕ) :=
  [(0, 1), (0, 5), (0, 25), (1, 2), (1, 6), (1, 26), (2, 3), (2, 7), (2, 27), (3, 4), (3, 8), (3, 28), (4, 9), (4, 29), (5, 6), (5, 10), (5, 30), (6, 7), (6, 11), (6, 31), (7, 8), (7, 12), (7, 32), (8, 9), (8, 13), (8, 33), (9, 14), (9, 34), (10, 11), (10, 15), (10, 35), (11, 12), (11, 16), (11, 36), (12, 13), (12, 17), (12, 37), (13, 14), (13, 18), (13, 38), (14, 19), (14, 39), (15, 16), (15, 20), (15, 40), (16, 17), (16, 21), (16, 41), (17, 18), (17, 22), (17, 42), (18, 19), (18, 23), (18, 43), (19, 24), (19, 44), (20, 21), (20, 45), (21, 22), (21, 46), (22, 23), (22, 47), (23, 24), (23, 48), (24, 49), (25, 26), (25, 30), (25, 50), (26, 27), (26, 31), (26, 51), (27, 28), (27, 32), (27, 52), (28, 29), (28, 33), (28, 53), (29, 34), (29, 54), (30, 31), (30, 35), (30, 55), (31, 32), (31, 36), (31, 56), (32, 33), (32, 37), (32, 57), (33, 34), (33, 38), (33, 58), (34, 39), (34, 59), (35, 36), (35, 40), (35, 60), (36, 37), (36, 41), (36, 61), (37, 38), (37, 42), (37, 62), (38, 39), (38, 43), (38, 63), (39, 44), (39, 64), (40, 41), (40, 45), (40, 65), (41, 42), (41, 46), (41, 66), (42, 43), (42, 47), (42, 67), (43, 44), (43, 48), (43, 68), (44, 49), (44, 69), (45, 46), (45, 70), (46, 47), (46, 71), (47, 48), (47, 72), (48, 49), (48, 73), (49, 74), (50, 51), (50, 55), (50, 75), (51, 52), (51, 56), (51, 76), (52, 53), (52, 57), (52, 77), (53, 54), (53, 58), (53, 78), (54, 59), (54, 79), (55, 56), (55, 60), (55, 80), (56, 57), (56, 61), (56, 81), (57, 58), (57, 62), (57, 82), (58, 59), (58, 63), (58, 83), (59, 64), (59, 84), (60, 61), (60, 65), (60, 85), (61, 62), (61, 66), (61, 86), (62, 63), (62, 67), (62, 87), (63, 64), (63, 68), (63, 88), (64, 69), (64, 89), (65, 66), (65, 70), (65, 90), (66, 67), (66, 71), (66, 91), (67, 68), (67, 72), (67, 92), (68, 69), (68, 73), (68, 93), (69, 74), (69, 94), (70, 71), (70, 95), (71, 72), (71, 96), (72, 73), (72, 97), (73, 74), (73, 98), (74, 99), (75, 76), (75, 80), (75, 100), (76, 77), (76, 81), (76, 101), (77, 78), (77, 82), (77, 102), (78, 79), (78, 83), (78, 103), (79, 84), (79, 104), (80, 81), (80, 85), (80, 105), (81, 82), (81, 86), (81, 106), (82, 83), (82, 87), (82, 107), (83, 84), (83, 88), (83, 108), (84, 89), (84, 109), (85, 86), (85, 90), (85, 110), (86, 87), (86, 91), (86, 111), (87, 88), (87, 92), (87, 112), (88, 89), (88, 93), (88, 113), (89, 94), (89, 114), (90, 91), (90, 95), (90, 115), (91, 92), (91, 96), (91, 116), (92, 93), (92, 97), (92, 117), (93, 94), (93, 98), (93, 118), (94, 99), (94, 119), (95, 96), (95, 120), (96, 97), (96, 121), (97, 98), (97, 122), (98, 99), (98, 123), (99, 124), (100, 101), (100, 105), (101, 102), (101, 106), (102, 103), (102, 107), (103, 104), (103, 108), (104, 109), (105, 106), (105, 110), (106, 107), (106, 111), (107, 108), (107, 112), (108, 109), (108, 113), (109, 114), (110, 111), (110, 115), (111, 112), (111, 116), (112, 113), (112, 117), (113, 114), (113, 118), (114, 119), (115, 116), (115, 120), (116, 117), (116, 121), (117, 118), (117, 122), (118, 119), (118, 123), (119, 124), (120, 121), (121, 122), (122, 123), (123, 124)]

/-- potencjały-certyfikat dla `krata5x5x5` (prąd 3187668 wpływa w 0, wypływa w 124). -/
def phi_krata5x5x5 : List ℤ :=
  [3776462, 2713906, 2280448, 2079664, 1995684, 2713906, 2399357, 2164111, 2021262, 1953694, 2280448, 2164111, 2037343, 1940386, 1888231, 2079664, 2021262, 1940386, 1866863, 1822768, 1995684, 1953694, 1888231, 1822768, 1780778, 2713906, 2399357, 2164111, 2021262, 1953694, 2399357, 2240751, 2082145, 1968455, 1909599, 2164111, 2082145, 1977721, 1888231, 1836076, 2021262, 1968455, 1888231, 1808007, 1755200, 1953694, 1909599, 1836076, 1755200, 1696798, 2280448, 2164111, 2037343, 1940386, 1888231, 2164111, 2082145, 1977721, 1888231, 1836076, 2037343, 1977721, 1888231, 1798741, 1739119, 1940386, 1888231, 1798741, 1694317, 1612351, 1888231, 1836076, 1739119, 1612351, 1496014, 2079664, 2021262, 1940386, 1866863, 1822768, 2021262, 1968455, 1888231, 1808007, 1755200, 1940386, 1888231, 1798741, 1694317, 1612351, 1866863, 1808007, 1694317, 1535711, 1377105, 1822768, 1755200, 1612351, 1377105, 1062556, 1995684, 1953694, 1888231, 1822768, 1780778, 1953694, 1909599, 1836076, 1755200, 1696798, 1888231, 1836076, 1739119, 1612351, 1496014, 1822768, 1755200, 1612351, 1377105, 1062556, 1780778, 1696798, 1496014, 1062556, 0]

/-- **V-15.7a** (l. 1415) „Ścieżka z 64 węzłów: 63 kroki i opór 63.” -/
theorem V_15_7a : JestOporem E_sciezka64 0 63 63 := by
  have := opor_z_certyfikatu E_sciezka64 64 0 63 1 phi_sciezka64 (by decide +kernel) (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have e : (phi_sciezka64.getD 0 0 - phi_sciezka64.getD 63 0 : ℤ) = 63 := by decide +kernel
  rw [e] at this; norm_num at this; exact this

/-- **V-15.7b** (l. 1417) „Pierścień z 64 węzłów, punkty naprzeciw siebie: 32 kroki, ale opór
tylko 16, bo prąd płynie naraz dwiema połówkami pierścienia.” -/
theorem V_15_7b : JestOporem E_pierscien64 0 32 16 := by
  have := opor_z_certyfikatu E_pierscien64 64 0 32 2 phi_pierscien64 (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have e : (phi_pierscien64.getD 0 0 - phi_pierscien64.getD 32 0 : ℤ) = 32 := by decide +kernel
  rw [e] at this; norm_num at this; exact this

/-- **V-15.7c** (l. 1419) „Krata przestrzenna pięć na pięć na pięć, od rogu do rogu: 12 kroków
i opór około 1,18.” Dokładnie: `R = 1888231/1593834 ≈ 1,1847`. -/
theorem V_15_7c : JestOporem E_krata5x5x5 0 124 (1888231 / 1593834) ∧
    (1.18 : ℝ) < 1888231 / 1593834 ∧ (1888231 / 1593834 : ℝ) < 1.19 := by
  refine ⟨?_, by norm_num, by norm_num⟩
  have := opor_z_certyfikatu E_krata5x5x5 125 0 124 3187668 phi_krata5x5x5 (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have e : (phi_krata5x5x5.getD 0 0 - phi_krata5x5x5.getD 124 0 : ℤ) = 3776462 := by
    decide +kernel
  rw [e] at this
  convert this using 1
  norm_num

/-- **V-15.7e** (l. 1423) „ścieżka z 15 węzłów i krata osiem na osiem. Obie mają 14 kroków.
Opór ścieżki wynosi 14. Opór kraty wynosi 2,729. Ponad pięć razy mniej.”
Dokładnie: opór kraty `R = 982871/360161 ≈ 2,72898`; `14/R > 5`. -/
theorem V_15_7e : JestOporem E_sciezka15 0 14 14 ∧ JestOporem E_krata8 0 63 (982871 / 360161) ∧
    (2.7285 : ℝ) < 982871 / 360161 ∧ (982871 / 360161 : ℝ) < 2.7295 ∧
    (5 : ℝ) < 14 / (982871 / 360161) := by
  refine ⟨?_, ?_, by norm_num, by norm_num, by norm_num⟩
  · have := opor_z_certyfikatu E_sciezka15 15 0 14 1 phi_sciezka15 (by decide +kernel) (by decide)
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    have e : (phi_sciezka15.getD 0 0 - phi_sciezka15.getD 14 0 : ℤ) = 14 := by decide +kernel
    rw [e] at this; norm_num at this; exact this
  · have := opor_z_certyfikatu E_krata8 64 0 63 720322 phi_krata8 (by decide +kernel) (by decide)
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    have e : (phi_krata8.getD 0 0 - phi_krata8.getD 63 0 : ℤ) = 1965742 := by decide +kernel
    rw [e] at this
    convert this using 1
    norm_num

/-- **V-17.2** (l. 1539) „pierścień z ośmiu węzłów … dwie drogi po cztery, równolegle, dają
opór 2.” -/
theorem V_17_2 : JestOporem E_pierscien8 0 4 2 := by
  have := opor_z_certyfikatu E_pierscien8 8 0 4 2 phi_pierscien8 (by decide +kernel) (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have e : (phi_pierscien8.getD 0 0 - phi_pierscien8.getD 4 0 : ℤ) = 4 := by decide +kernel
  rw [e] at this; norm_num at this; exact this

/-- **V-17.11** (l. 1569) „trzy równoległe drogi łączą te same dwa punkty … Opór między końcami
jest stały, 4/3” (MODEL: trzy drogi po 4 połączenia, jak w pierścieniu z V-17.2 plus trzecia). -/
theorem V_17_11 : JestOporem E_theta 0 1 (4 / 3) := by
  have := opor_z_certyfikatu E_theta 11 0 1 3 phi_theta (by decide +kernel) (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have e : (phi_theta.getD 0 0 - phi_theta.getD 1 0 : ℤ) = 4 := by decide +kernel
  rw [e] at this; norm_num at this; exact this

/-! ## Rozdział 16. Kłótnia trzech wskazówek -/

/-- **V-16.1** (l. 1471) „Każda para z osobna jest w porządku. Wszystkie trzy naraz się
blokują. Dodaj czwarte koło … kręcą się bez kłopotu. Problem jest w nieparzystej pętli.”

MODEL: koło `i` kręci się w kierunku `s i`; zazębienie odwraca kierunek (`s (i+1) = ¬ s i`);
pętla `n` kół zamyka się, gdy koło `n` to znowu koło 0 (`s n = s 0`). Udowodnione dla każdego
`n`: obrót jest możliwy dokładnie wtedy, gdy `n` jest parzyste (w tym: 3 — nie, 4 — tak). -/
theorem V_16_1 (n : ℕ) :
    (∃ s : ℕ → Bool, (∀ i, s (i + 1) = !s i) ∧ s n = s 0) ↔ n % 2 = 0 := by
  constructor
  · rintro ⟨s, hs, hn⟩
    have key : ∀ i, s i = if i % 2 = 0 then s 0 else !s 0 := by
      intro i
      induction i with
      | zero => simp
      | succ i ih =>
        rw [hs, ih]
        rcases Nat.mod_two_eq_zero_or_one i with h | h
        · have : (i + 1) % 2 = 1 := by omega
          simp [h, this]
        · have : (i + 1) % 2 = 0 := by omega
          simp [h, this]
    rw [key n] at hn
    by_contra hc
    rw [if_neg hc] at hn
    cases h0 : s 0 <;> simp [h0] at hn
  · intro h
    refine ⟨fun i => decide (i % 2 = 1), fun i => ?_, ?_⟩
    · rcases Nat.mod_two_eq_zero_or_one i with h' | h'
      · have : (i + 1) % 2 = 1 := by omega
        simp [h', this]
      · have : (i + 1) % 2 = 0 := by omega
        simp [h', this]
    · simp [h]

/-- **V-16.2** (l. 1479) „każda para wskazówek najbardziej lubi stać dokładnie naprzeciw …
trzecia? Nie może być naprzeciw obu naraz.” (kąty na okręgu: `Real.Angle`). -/
theorem V_16_2 : ¬ ∃ a b c : Real.Angle, b = a + π ∧ c = a + π ∧ c = b + π := by
  rintro ⟨a, b, c, h1, h2, h3⟩
  have hbc : b = c := by rw [h1, h2]
  rw [hbc] at h3
  have : (π : Real.Angle) = 0 := by
    calc (π : Real.Angle) = (c + π) - c := by abel
      _ = c - c := by rw [← h3]
      _ = 0 := sub_self c
  exact Real.Angle.pi_ne_zero this

/-- koszt trzech wskazówek, gdy każda para woli stać naprzeciw: `Σ (1 + cos(θᵢ − θⱼ))`
(jednostka = siła sprzężenia). -/
noncomputable def kosztTr (θ1 θ2 θ3 : ℝ) : ℝ :=
  (1 + cos (θ1 - θ2)) + (1 + cos (θ2 - θ3)) + (1 + cos (θ3 - θ1))

/-- chiralność (skrętność) ustawienia. -/
noncomputable def chir (θ1 θ2 θ3 : ℝ) : ℝ := sin (θ1 - θ2) + sin (θ2 - θ3) + sin (θ3 - θ1)

lemma kosztTr_xy (θ1 θ2 θ3 : ℝ) :
    kosztTr θ1 θ2 θ3 = 3 + cos (θ1 - θ2) + cos (θ2 - θ3) + cos ((θ1 - θ2) + (θ2 - θ3)) := by
  unfold kosztTr; rw [show θ3 - θ1 = -((θ1 - θ2) + (θ2 - θ3)) by ring, cos_neg]; ring

lemma chir_xy (θ1 θ2 θ3 : ℝ) :
    chir θ1 θ2 θ3 = sin (θ1 - θ2) + sin (θ2 - θ3) - sin ((θ1 - θ2) + (θ2 - θ3)) := by
  unfold chir; rw [show θ3 - θ1 = -((θ1 - θ2) + (θ2 - θ3)) by ring, sin_neg]; ring

lemma sos_tr (x y : ℝ) :
    2 * (3 + cos x + cos y + cos (x + y)) - 3 = (cos x + cos y + 1) ^ 2 + (sin x - sin y) ^ 2 := by
  rw [cos_add]
  linear_combination (-1 : ℝ) * sin_sq_add_cos_sq x - sin_sq_add_cos_sq y

lemma cos23 : cos (2 * π / 3) = -1 / 2 := by
  rw [show 2 * π / 3 = π - π / 3 by ring, cos_pi_sub, cos_pi_div_three]; ring
lemma sin23 : sin (2 * π / 3) = √3 / 2 := by
  rw [show 2 * π / 3 = π - π / 3 by ring, sin_pi_sub, sin_pi_div_three]
lemma cos43 : cos (4 * π / 3) = -1 / 2 := by
  rw [show 4 * π / 3 = π / 3 + π by ring, cos_add_pi, cos_pi_div_three]; ring
lemma sin43 : sin (4 * π / 3) = -(√3 / 2) := by
  rw [show 4 * π / 3 = π / 3 + π by ring, sin_add_pi, sin_pi_div_three]

/-- **V-16.4** (l. 1483–1489) „Najtańszy kompromis to rozstawienie co trzecią część obrotu …
da się zrobić na dwa sposoby … lustrzanymi odbiciami … Żadnym obrotem całej tarczy nie zamienisz
jednego w drugie … Dwa stany: lewy i prawy … To jest bit.”

Kąty jako ułamek obrotu: `2π/3` = ⅓ obrotu, `4π/3` = ⅔ obrotu.
Udowodnione: (1) koszt ≥ 3/2 zawsze; (2) koszt = 3/2 dokładnie wtedy, gdy różnice faz mają
`cos = −1/2` i równe `sin` — a wtedy chiralność wynosi `±3√3/2`: dokładnie dwie klasy;
(3) obie klasy są osiągane: `(0, 2π/3, 4π/3)` (chiralność −3√3/2) i `(0, 4π/3, 2π/3)` (+3√3/2);
(4) obrót całej tarczy nie zmienia chiralności, więc stanów nie da się zamienić obrotem. -/
theorem V_16_4 :
    (∀ θ1 θ2 θ3, 3 / 2 ≤ kosztTr θ1 θ2 θ3) ∧
    (∀ θ1 θ2 θ3, kosztTr θ1 θ2 θ3 = 3 / 2 →
      cos (θ1 - θ2) = -1 / 2 ∧ cos (θ2 - θ3) = -1 / 2 ∧ sin (θ1 - θ2) = sin (θ2 - θ3) ∧
      (chir θ1 θ2 θ3 = 3 * √3 / 2 ∨ chir θ1 θ2 θ3 = -(3 * √3 / 2))) ∧
    (kosztTr 0 (2 * π / 3) (4 * π / 3) = 3 / 2 ∧ chir 0 (2 * π / 3) (4 * π / 3) = -(3 * √3 / 2) ∧
     kosztTr 0 (4 * π / 3) (2 * π / 3) = 3 / 2 ∧ chir 0 (4 * π / 3) (2 * π / 3) = 3 * √3 / 2) ∧
    (∀ θ1 θ2 θ3 φ, chir (θ1 + φ) (θ2 + φ) (θ3 + φ) = chir θ1 θ2 θ3) := by
  have h3 : 0 < √3 := Real.sqrt_pos.mpr (by norm_num)
  have h3sq : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro θ1 θ2 θ3
    rw [kosztTr_xy]
    have := sos_tr (θ1 - θ2) (θ2 - θ3)
    nlinarith [sq_nonneg (cos (θ1 - θ2) + cos (θ2 - θ3) + 1), sq_nonneg (sin (θ1 - θ2) - sin (θ2 - θ3))]
  · intro θ1 θ2 θ3 h
    rw [kosztTr_xy] at h
    set x := θ1 - θ2
    set y := θ2 - θ3
    have hs := sos_tr x y
    have hA : cos x + cos y + 1 = 0 := by
      nlinarith [sq_nonneg (cos x + cos y + 1), sq_nonneg (sin x - sin y)]
    have hB : sin x = sin y := by
      have : (sin x - sin y) ^ 2 = 0 := by
        nlinarith [sq_nonneg (cos x + cos y + 1), sq_nonneg (sin x - sin y)]
      linarith [pow_eq_zero_iff (n := 2) (two_ne_zero) |>.mp this]
    have hcc : cos x = cos y := by
      have e : (cos x - cos y) * (cos x + cos y) = 0 := by
        nlinarith [sin_sq_add_cos_sq x, sin_sq_add_cos_sq y]
      rcases mul_eq_zero.mp e with e | e
      · linarith
      · linarith
    have hcx : cos x = -1 / 2 := by linarith
    have hcy : cos y = -1 / 2 := by linarith
    refine ⟨hcx, hcy, hB, ?_⟩
    rw [chir_xy, sin_add, ← hB, hcx, hcy]
    have hsx : sin x ^ 2 = 3 / 4 := by nlinarith [sin_sq_add_cos_sq x]
    have : (sin x - √3 / 2) * (sin x + √3 / 2) = 0 := by nlinarith
    rcases mul_eq_zero.mp this with e | e
    · left; have : sin x = √3 / 2 := by linarith
      rw [this]; ring
    · right; have : sin x = -(√3 / 2) := by linarith
      rw [this]; ring
  · refine ⟨?_, ?_, ?_, ?_⟩
    · unfold kosztTr
      rw [show (0 : ℝ) - 2 * π / 3 = -(2 * π / 3) by ring,
        show 2 * π / 3 - 4 * π / 3 = -(2 * π / 3) by ring, show 4 * π / 3 - 0 = 4 * π / 3 by ring,
        cos_neg, cos23, cos43]; norm_num
    · unfold chir
      rw [show (0 : ℝ) - 2 * π / 3 = -(2 * π / 3) by ring,
        show 2 * π / 3 - 4 * π / 3 = -(2 * π / 3) by ring, show 4 * π / 3 - 0 = 4 * π / 3 by ring,
        sin_neg, sin23, sin43]; ring
    · unfold kosztTr
      rw [show (0 : ℝ) - 4 * π / 3 = -(4 * π / 3) by ring,
        show 4 * π / 3 - 2 * π / 3 = 2 * π / 3 by ring, show 2 * π / 3 - 0 = 2 * π / 3 by ring,
        cos_neg, cos23, cos43]; norm_num
    · unfold chir
      rw [show (0 : ℝ) - 4 * π / 3 = -(4 * π / 3) by ring,
        show 4 * π / 3 - 2 * π / 3 = 2 * π / 3 by ring, show 2 * π / 3 - 0 = 2 * π / 3 by ring,
        sin_neg, sin23, sin43]; ring
  · intro θ1 θ2 θ3 φ
    unfold chir
    rw [show θ1 + φ - (θ2 + φ) = θ1 - θ2 by ring, show θ2 + φ - (θ3 + φ) = θ2 - θ3 by ring,
      show θ3 + φ - (θ1 + φ) = θ3 - θ1 by ring]

lemma polowkowe_cos (a b : ℝ) :
    1 + cos (2 * a) + cos (2 * b) + cos (2 * a + 2 * b) = 4 * cos a * cos b * cos (a + b) := by
  rw [cos_add (2 * a) (2 * b), cos_two_mul, cos_two_mul, sin_two_mul, sin_two_mul, cos_add]
  ring

lemma polowkowe_sin (a b : ℝ) :
    sin (2 * a) + sin (2 * b) - sin (2 * a + 2 * b) = 4 * sin a * sin b * sin (a + b) := by
  rw [sin_add (2 * a) (2 * b), sin_two_mul, sin_two_mul, cos_two_mul, cos_two_mul, sin_add]
  linear_combination (-4 * sin a * cos a) * sin_sq_add_cos_sq b
    + (-4 * sin b * cos b) * sin_sq_add_cos_sq a

/-- gdy chiralność znika (dwie wskazówki się spotykają), koszt jest co najmniej 2. -/
lemma chir_zero_koszt (x y : ℝ) (h : sin x + sin y - sin (x + y) = 0) :
    2 ≤ 3 + cos x + cos y + cos (x + y) := by
  set a := x / 2
  set b := y / 2
  have hx : x = 2 * a := by simp only [a]; ring
  have hy : y = 2 * b := by simp only [b]; ring
  rw [hx, hy] at h ⊢
  rw [polowkowe_sin] at h
  have key := polowkowe_cos a b
  suffices 0 ≤ 4 * cos a * cos b * cos (a + b) by linarith
  have h' : sin a * sin b * sin (a + b) = 0 := by linarith
  rcases mul_eq_zero.mp h' with h2 | h2
  · rcases mul_eq_zero.mp h2 with h3 | h3
    · rw [cos_add, h3, zero_mul, sub_zero]; nlinarith [sq_nonneg (cos a * cos b)]
    · rw [cos_add, h3, mul_zero, sub_zero]; nlinarith [sq_nonneg (cos a * cos b)]
  · have hb : cos b = cos (a + b) * cos a := by
      have := cos_sub (a + b) a
      rw [show a + b - a = b by ring, h2, zero_mul, add_zero] at this
      exact this
    rw [hb]; nlinarith [sq_nonneg (cos a * cos (a + b))]

/-- **V-16.5** (l. 1495–1499, 1501) „Licząc w jednostkach siły sprzężenia, kompromis kosztuje
półtorej jednostki, a ustawienie na szczycie przełęczy dwie. Między dolinami jest więc przełęcz
wysokości pół jednostki.”

Udowodnione (przełęcz w sensie „górskiej drogi”): (1) KAŻDA ciągła droga od ustawienia o
dodatniej chiralności do ustawienia o ujemnej przechodzi przez punkt o koszcie ≥ 2
(twierdzenie o wartości pośredniej + lemat: zerowa chiralność ⇒ koszt ≥ 2); (2) ISTNIEJE droga
`(0, u, 2u)`, `u ∈ [2π/3, 4π/3]`, między dwoma stanami chiralnymi, na której koszt nie
przekracza 2. Zatem wysokość przełęczy to dokładnie 2 − 3/2 = 1/2. -/
theorem V_16_5 :
    (∀ g1 g2 g3 : ℝ → ℝ, Continuous g1 → Continuous g2 → Continuous g3 →
      chir (g1 1) (g2 1) (g3 1) < 0 → 0 < chir (g1 0) (g2 0) (g3 0) →
      ∃ t ∈ Set.Icc (0 : ℝ) 1, 2 ≤ kosztTr (g1 t) (g2 t) (g3 t)) ∧
    (∀ u ∈ Set.Icc (2 * π / 3) (4 * π / 3), kosztTr 0 u (2 * u) ≤ 2) ∧
    kosztTr 0 (2 * π / 3) (2 * (2 * π / 3)) = 3 / 2 ∧ kosztTr 0 (4 * π / 3) (2 * (4 * π / 3)) = 3 / 2 ∧
    chir 0 (2 * π / 3) (2 * (2 * π / 3)) < 0 ∧ 0 < chir 0 (4 * π / 3) (2 * (4 * π / 3)) := by
  have h3 : 0 < √3 := Real.sqrt_pos.mpr (by norm_num)
  have path : ∀ u, kosztTr 0 u (2 * u) = 2 + 2 * cos u * (1 + cos u) := by
    intro u; unfold kosztTr
    rw [show (0 : ℝ) - u = -u by ring, show u - 2 * u = -u by ring, show 2 * u - 0 = 2 * u by ring,
      cos_neg, cos_two_mul]; ring
  have pathc : ∀ u, chir 0 u (2 * u) = 2 * sin u * (cos u - 1) := by
    intro u; unfold chir
    rw [show (0 : ℝ) - u = -u by ring, show u - 2 * u = -u by ring, show 2 * u - 0 = 2 * u by ring,
      sin_neg, sin_two_mul]; ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro g1 g2 g3 c1 c2 c3 h1 h0
    have hc : ContinuousOn (fun t => chir (g1 t) (g2 t) (g3 t)) (Set.Icc 0 1) := by
      apply Continuous.continuousOn; unfold chir; fun_prop
    obtain ⟨t, ht, hz⟩ := intermediate_value_Icc' (zero_le_one) hc ⟨h1.le, h0.le⟩
    refine ⟨t, ht, ?_⟩
    rw [kosztTr_xy]
    apply chir_zero_koszt
    rw [← chir_xy]; exact hz
  · rintro u ⟨hu1, hu2⟩
    rw [path]
    have hc : cos u ≤ 0 := cos_nonpos_of_pi_div_two_le_of_le (by linarith [pi_pos]) (by linarith [pi_pos])
    have hc1 : -1 ≤ cos u := neg_one_le_cos u
    nlinarith
  · rw [path, cos23]; norm_num
  · rw [path, cos43]; norm_num
  · rw [pathc, cos23, sin23]; nlinarith
  · rw [pathc, cos43, sin43]; nlinarith

/-- **V-16.6** (l. 1503) „Przy sprzężeniu odwrotnym, w którym pary lubią stać razem, wszystkie
trzy wskazówki ustawiłyby się w jednym kierunku i żadnego bitu by nie było.”

MODEL: koszt `Σ (1 − cos(θᵢ − θⱼ))`. Udowodnione: koszt ≥ 0, a koszt = 0 tylko gdy obie różnice
faz są wielokrotnościami pełnego obrotu — jedna klasa ustawień (z dokładnością do obrotu). -/
theorem V_16_6 (θ1 θ2 θ3 : ℝ) :
    0 ≤ (1 - cos (θ1 - θ2)) + (1 - cos (θ2 - θ3)) + (1 - cos (θ3 - θ1)) ∧
    ((1 - cos (θ1 - θ2)) + (1 - cos (θ2 - θ3)) + (1 - cos (θ3 - θ1)) = 0 →
      (∃ m : ℤ, θ1 - θ2 = m * (2 * π)) ∧ (∃ k : ℤ, θ2 - θ3 = k * (2 * π))) := by
  have c1 := cos_le_one (θ1 - θ2)
  have c2 := cos_le_one (θ2 - θ3)
  have c3 := cos_le_one (θ3 - θ1)
  refine ⟨by linarith, fun h => ?_⟩
  have e1 : cos (θ1 - θ2) = 1 := by linarith
  have e2 : cos (θ2 - θ3) = 1 := by linarith
  obtain ⟨m, hm⟩ := (cos_eq_one_iff _).mp e1
  obtain ⟨k, hk⟩ := (cos_eq_one_iff _).mp e2
  exact ⟨⟨m, hm.symm⟩, ⟨k, hk.symm⟩⟩

lemma trzy_cos (t : ℝ) : cos t + cos (t + 2 * π / 3) + cos (t + 4 * π / 3) = 0 := by
  rw [cos_add, cos_add, cos23, sin23, cos43, sin43]; ring

/-- znak orientacji trójkąta. -/
def zn (σ : Bool) : ℝ := if σ then 1 else -1

/-- kąt `k`-tej wskazówki trójkąta o obrocie `α` i orientacji `σ` (rozstawienie co 120°). -/
noncomputable def wsk (α : ℝ) (σ : Bool) (k : ℝ) : ℝ := α + zn σ * (2 * π * k / 3)

/-- koszt kontaktu dwóch trójkątów (odpowiadające sobie wskazówki lubią patrzeć w tę samą
stronę), w jednostkach słabego sprzężenia. -/
noncomputable def kontakt (α : ℝ) (σ : Bool) (α' : ℝ) (σ' : Bool) : ℝ :=
  (1 - cos (wsk α σ 0 - wsk α' σ' 0)) + (1 - cos (wsk α σ 1 - wsk α' σ' 1)) +
  (1 - cos (wsk α σ 2 - wsk α' σ' 2))

lemma kontakt_nieuj (α : ℝ) (σ : Bool) (α' : ℝ) (σ' : Bool) : 0 ≤ kontakt α σ α' σ' := by
  unfold kontakt
  linarith [cos_le_one (wsk α σ 0 - wsk α' σ' 0), cos_le_one (wsk α σ 1 - wsk α' σ' 1),
    cos_le_one (wsk α σ 2 - wsk α' σ' 2)]

lemma kontakt_zgodne (α : ℝ) (σ : Bool) : kontakt α σ α σ = 0 := by
  unfold kontakt; simp

lemma kontakt_przeciwne (α α' : ℝ) (σ σ' : Bool) (h : σ ≠ σ') : kontakt α σ α' σ' = 3 := by
  set t := α - α'
  cases σ <;> cases σ'
  · exact absurd rfl h
  · -- σ = false, σ' = true: różnice t, t − 4π/3, t − 8π/3
    have k := trzy_cos t
    unfold kontakt wsk zn
    simp only [Bool.false_eq_true, if_false, if_true]
    have e1 : α + -1 * (2 * π * 0 / 3) - (α' + 1 * (2 * π * 0 / 3)) = t := by simp only [t]; ring
    have e2 : cos (α + -1 * (2 * π * 1 / 3) - (α' + 1 * (2 * π * 1 / 3))) = cos (t + 2 * π / 3) := by
      rw [show α + -1 * (2 * π * 1 / 3) - (α' + 1 * (2 * π * 1 / 3)) = (t + 2 * π / 3) - 2 * π by
        simp only [t]; ring, cos_sub_two_pi]
    have e3 : cos (α + -1 * (2 * π * 2 / 3) - (α' + 1 * (2 * π * 2 / 3))) = cos (t + 4 * π / 3) := by
      rw [show α + -1 * (2 * π * 2 / 3) - (α' + 1 * (2 * π * 2 / 3)) = (t + 4 * π / 3) - 2 * π - 2 * π by
        simp only [t]; ring, cos_sub_two_pi, cos_sub_two_pi]
    rw [e1, e2, e3]; linarith
  · -- σ = true, σ' = false: różnice t, t + 4π/3, t + 8π/3
    have k := trzy_cos t
    unfold kontakt wsk zn
    simp only [Bool.false_eq_true, if_false, if_true]
    have e1 : α + 1 * (2 * π * 0 / 3) - (α' + -1 * (2 * π * 0 / 3)) = t := by simp only [t]; ring
    have e2 : cos (α + 1 * (2 * π * 1 / 3) - (α' + -1 * (2 * π * 1 / 3))) = cos (t + 4 * π / 3) := by
      rw [show α + 1 * (2 * π * 1 / 3) - (α' + -1 * (2 * π * 1 / 3)) = t + 4 * π / 3 by
        simp only [t]; ring]
    have e3 : cos (α + 1 * (2 * π * 2 / 3) - (α' + -1 * (2 * π * 2 / 3))) = cos (t + 2 * π / 3) := by
      rw [show α + 1 * (2 * π * 2 / 3) - (α' + -1 * (2 * π * 2 / 3)) = (t + 2 * π / 3) + 2 * π by
        simp only [t]; ring, cos_add_two_pi]
    rw [e1, e2, e3]; linarith
  · exact absurd rfl h

/-- **V-16.7** (l. 1509–1511) „Jeśli oba trójkąty mają tę samą orientację, wystarczy, że jeden
obróci się względem drugiego … Koszt kontaktu spada do zera. Jeśli orientacje są przeciwne,
żaden obrót nie pomoże … koszt zostaje ten sam, trzy jednostki słabego sprzężenia.”
(Dodatek B: „suma trzech kosinusów co 120° = 0”.) -/
theorem V_16_7 :
    (∀ t : ℝ, cos t + cos (t + 2 * π / 3) + cos (t + 4 * π / 3) = 0) ∧
    (∀ α σ α' σ', 0 ≤ kontakt α σ α' σ') ∧
    (∀ α σ, kontakt α σ α σ = 0) ∧
    (∀ α α' : ℝ, ∀ σ σ' : Bool, σ ≠ σ' → kontakt α σ α' σ' = 3) :=
  ⟨trzy_cos, kontakt_nieuj, kontakt_zgodne, kontakt_przeciwne⟩

/-- **V-16.8** (l. 1511–1513) „A gdy takich trójkątów jest cała sieć? … Na granicy między
obszarem lewym a prawym płaci się za każdy styk. Granica staje się osobnym obiektem z własną
energią”.

MODEL: dowolna sieć trójkątów (lista styków `S`), orientacje `σ`, obroty `α`. Udowodnione:
energia ≥ 3 · (liczba styków o przeciwnych orientacjach), z równością przy wspólnym obrocie
`α ≡ 0` — czyli najniższa energia przy danych etykietach to dokładnie „3 za każdy styk na
granicy” (model Isinga dla etykiet lewo/prawo). -/
theorem V_16_8 (S : List (ℕ × ℕ)) (σ : ℕ → Bool) :
    (∀ α : ℕ → ℝ, 3 * ((S.filter fun e => σ e.1 != σ e.2).length : ℝ) ≤
      (S.map fun e => kontakt (α e.1) (σ e.1) (α e.2) (σ e.2)).sum) ∧
    (S.map fun e => kontakt 0 (σ e.1) 0 (σ e.2)).sum =
      3 * ((S.filter fun e => σ e.1 != σ e.2).length : ℝ) := by
  constructor
  · intro α
    induction S with
    | nil => simp
    | cons e S ih =>
      simp only [List.filter_cons, List.map_cons, List.sum_cons]
      by_cases h : σ e.1 = σ e.2
      · have hb : (σ e.1 != σ e.2) = false := by simp [h]
        have k0 := kontakt_nieuj (α e.1) (σ e.1) (α e.2) (σ e.2)
        simp only [hb, Bool.false_eq_true, ite_false]
        linarith
      · have hb : (σ e.1 != σ e.2) = true := by simpa using h
        simp only [hb, ite_true, List.length_cons]
        rw [kontakt_przeciwne _ _ _ _ h]; push_cast; linarith
  · induction S with
    | nil => simp
    | cons e S ih =>
      simp only [List.filter_cons, List.map_cons, List.sum_cons]
      by_cases h : σ e.1 = σ e.2
      · have hb : (σ e.1 != σ e.2) = false := by simp [h]
        have k0 : kontakt 0 (σ e.1) 0 (σ e.2) = 0 := by rw [h]; exact kontakt_zgodne 0 _
        simp only [hb, Bool.false_eq_true, ite_false]
        rw [k0, zero_add]; exact ih
      · have hb : (σ e.1 != σ e.2) = true := by simpa using h
        simp only [hb, ite_true, List.length_cons]
        rw [kontakt_przeciwne _ _ _ _ h, ih]; push_cast; ring

lemma sos2 (a b : ℝ) : cos a + cos b - cos (a + b) ≤ 3 / 2 := by
  nlinarith [sq_nonneg (cos a + cos b - 1), sq_nonneg (sin a - sin b), sin_sq_add_cos_sq a,
    sin_sq_add_cos_sq b, cos_add a b]

/-- przełącznik: włączony przesuwa ulubioną różnicę faz o pół obrotu (`π` = ½ obrotu;
w minimum frustracji każda krawędź ustępuje o `π/3` = 1/6 obrotu). -/
def pol : Bool → ℝ
  | true => 1
  | false => 0

/-- koszt pętli trzech faz ze sprężynkami lubiącymi zgodność i przełącznikami `x`, `y`. -/
noncomputable def kosztBramki (x y : Bool) (φ1 φ2 φ3 : ℝ) : ℝ :=
  (1 - cos (φ2 - φ1 - π * pol x)) + (1 - cos (φ3 - φ2 - π * pol y)) + (1 - cos (φ1 - φ3))

lemma cos_53 : cos (-(π / 3 + π + π / 3)) = 1 / 2 := by
  rw [cos_neg, show π / 3 + π + π / 3 = -(π / 3) + 2 * π by ring, cos_add_two_pi, cos_neg,
    cos_pi_div_three]

/-- **V-16.10** (l. 1517) Ramka „bramka logiczna z pętli”: „Gdy włączony jest dokładnie jeden
przełącznik, pętla nie może się domknąć bez napięcia i najtańszy stan kosztuje półtorej
jednostki. Gdy oba są wyłączone albo oba włączone, … koszt spada do zera. To jest dokładnie
tabelka bramki XOR”.

Udowodnione dla wszystkich czterech ustawień: minimum kosztu (dolne ograniczenie dla wszystkich
faz + faza, która je osiąga) wynosi 3/2, gdy `x ⊕ y`, i 0 w przeciwnym razie. -/
theorem V_16_10 (x y : Bool) :
    (∀ φ1 φ2 φ3, (if xor x y then 3 / 2 else 0) ≤ kosztBramki x y φ1 φ2 φ3) ∧
    ∃ φ1 φ2 φ3, kosztBramki x y φ1 φ2 φ3 = if xor x y then 3 / 2 else 0 := by
  have nonneg : ∀ φ1 φ2 φ3, 0 ≤ kosztBramki x y φ1 φ2 φ3 := by
    intro φ1 φ2 φ3; unfold kosztBramki
    linarith [cos_le_one (φ2 - φ1 - π * pol x), cos_le_one (φ3 - φ2 - π * pol y),
      cos_le_one (φ1 - φ3)]
  cases x <;> cases y
  · refine ⟨fun φ1 φ2 φ3 => nonneg φ1 φ2 φ3, 0, 0, 0, ?_⟩
    show (1 - cos (0 - 0 - π * 0)) + (1 - cos (0 - 0 - π * 0)) + (1 - cos (0 - 0)) = (0 : ℝ)
    simp
  · refine ⟨fun φ1 φ2 φ3 => ?_, 0, π / 3, π / 3 + π / 3 + π, ?_⟩
    · show (3 / 2 : ℝ) ≤ (1 - cos (φ2 - φ1 - π * 0)) + (1 - cos (φ3 - φ2 - π * 1)) +
        (1 - cos (φ1 - φ3))
      rw [mul_zero, sub_zero, mul_one]
      have e : φ1 - φ3 = -((φ2 - φ1) + (φ3 - φ2 - π)) - π := by ring
      rw [e, cos_sub_pi (-((φ2 - φ1) + (φ3 - φ2 - π))), cos_neg]
      linarith [sos2 (φ2 - φ1) (φ3 - φ2 - π)]
    · show (1 - cos (π / 3 - 0 - π * 0)) + (1 - cos ((π / 3 + π / 3 + π) - π / 3 - π * 1)) +
        (1 - cos (0 - (π / 3 + π / 3 + π))) = (3 / 2 : ℝ)
      rw [show π / 3 - 0 - π * 0 = π / 3 by ring,
        show (π / 3 + π / 3 + π) - π / 3 - π * 1 = π / 3 by ring,
        show (0 : ℝ) - (π / 3 + π / 3 + π) = -(π / 3 + π + π / 3) by ring, cos_53,
        cos_pi_div_three]
      norm_num
  · refine ⟨fun φ1 φ2 φ3 => ?_, 0, π / 3 + π, π / 3 + π + π / 3, ?_⟩
    · show (3 / 2 : ℝ) ≤ (1 - cos (φ2 - φ1 - π * 1)) + (1 - cos (φ3 - φ2 - π * 0)) +
        (1 - cos (φ1 - φ3))
      rw [mul_zero, sub_zero, mul_one]
      have e : φ1 - φ3 = -((φ2 - φ1 - π) + (φ3 - φ2)) - π := by ring
      rw [e, cos_sub_pi (-((φ2 - φ1 - π) + (φ3 - φ2))), cos_neg]
      linarith [sos2 (φ2 - φ1 - π) (φ3 - φ2)]
    · show (1 - cos ((π / 3 + π) - 0 - π * 1)) + (1 - cos ((π / 3 + π + π / 3) - (π / 3 + π) - π * 0)) +
        (1 - cos (0 - (π / 3 + π + π / 3))) = (3 / 2 : ℝ)
      rw [show (π / 3 + π) - 0 - π * 1 = π / 3 by ring,
        show (π / 3 + π + π / 3) - (π / 3 + π) - π * 0 = π / 3 by ring,
        show (0 : ℝ) - (π / 3 + π + π / 3) = -(π / 3 + π + π / 3) by ring, cos_53,
        cos_pi_div_three]
      norm_num
  · refine ⟨fun φ1 φ2 φ3 => nonneg φ1 φ2 φ3, 0, π, 2 * π, ?_⟩
    show (1 - cos (π - 0 - π * 1)) + (1 - cos (2 * π - π - π * 1)) + (1 - cos (0 - 2 * π)) = (0 : ℝ)
    rw [show π - 0 - π * 1 = 0 by ring, show 2 * π - π - π * 1 = 0 by ring,
      show (0 : ℝ) - 2 * π = -(2 * π) by ring, cos_neg, cos_two_pi, cos_zero]
    norm_num

/-! ## Rozdział 17. Pętla, która pamięta -/

/-- **V-17.1** (l. 1529) „Możesz go przesuwać, przepychać w inne miejsce, rozkładać na kilka
płytszych skrętów. Nie możesz go usunąć.”

MODEL (dyskretna obręcz): `n` kawałków; `d i t` = skręt kawałka `i` w chwili `t` (ciągły w czasie
— nie rozpinamy paska); obręcz jest zapięta, więc suma skrętów to zawsze pełna liczba obrotów
`2πk`. Udowodnione: suma skrętów (liczba obrotów) jest taka sama na początku i na końcu każdego
takiego ruchu. Wersja ciągła: Mathlib `AddCircle.windingNumberIso` (π₁ okręgu ≅ ℤ). -/
theorem V_17_1 {n : ℕ} (d : Fin n → ℝ → ℝ) (hc : ∀ i, Continuous (d i))
    (hz : ∀ t, ∃ k : ℤ, ∑ i, d i t = 2 * π * k) : ∑ i, d i 1 = ∑ i, d i 0 := by
  set f := fun t => ∑ i, d i t with hfdef
  have fc : Continuous f := continuous_finsetSum _ (fun i _ => hc i)
  obtain ⟨k0, h0⟩ := hz 0
  obtain ⟨k1, h1⟩ := hz 1
  have half : ∀ k j : ℤ, 2 * π * k ≠ 2 * π * j + π := by
    intro k j h
    have : ((2 * k - 2 * j - 1 : ℤ) : ℝ) * π = 0 := by push_cast; linarith
    rcases mul_eq_zero.mp this with h' | h'
    · have : (2 * k - 2 * j - 1 : ℤ) = 0 := by exact_mod_cast h'
      omega
    · exact pi_ne_zero h'
  show f 1 = f 0
  rw [show f 1 = ∑ i, d i 1 from rfl, show f 0 = ∑ i, d i 0 from rfl, h0, h1]
  rcases lt_trichotomy k0 k1 with hlt | heq | hgt
  · exfalso
    have hk : (k0 : ℝ) + 1 ≤ k1 := by exact_mod_cast hlt
    obtain ⟨t, _, ht⟩ := intermediate_value_Icc (zero_le_one) fc.continuousOn
      (show 2 * π * k0 + π ∈ Set.Icc (f 0) (f 1) by
        simp only [hfdef]; rw [h0, h1]; constructor <;> nlinarith [pi_pos])
    obtain ⟨k, hk'⟩ := hz t
    exact half k k0 (by rw [← hk']; exact ht)
  · rw [heq]
  · exfalso
    have hk : (k1 : ℝ) + 1 ≤ k0 := by exact_mod_cast hgt
    obtain ⟨t, _, ht⟩ := intermediate_value_Icc' (zero_le_one) fc.continuousOn
      (show 2 * π * k1 + π ∈ Set.Icc (f 1) (f 0) by
        simp only [hfdef]; rw [h0, h1]; constructor <;> nlinarith [pi_pos])
    obtain ⟨k, hk'⟩ := hz t
    exact half k k1 (by rw [← hk']; exact ht)

/-- **V-17.0** (l. 1535) „Całość może wiedzieć coś, czego nie wie żaden kawałek.”

MODEL-ilustracja: trzy równie prawdopodobne bity, „skręt całości” = ich parzystość (XOR).
Każda para bitów (fragment) jest zgodna z każdą parzystością dokładnie w jednym przypadku —
fragment nic nie mówi o całości; cała trójka wyznacza ją jednoznacznie. -/
theorem V_17_0 :
    (∀ i j : Fin 3, i ≠ j → ∀ a b c : Bool,
      (Finset.univ.filter fun w : Fin 3 → Bool =>
        w i = a ∧ w j = b ∧ xor (xor (w 0) (w 1)) (w 2) = c).card = 1) := by
  decide

/-- **V-17.3** (l. 1541) „Skręt nie zmienia ani jednego węzła, ani jednego połączenia, ani
oporu. Opór zostaje równy 2 przy każdym ustawieniu.” — w modelu opór (V-17.2) jest określony
przez same krawędzie, a skręt w ogóle w nim nie występuje; trywialne z definicji. (Treść
matematyczna: poniżej to samo twierdzenie co V-17.2, pod nazwą przejścia.) -/
theorem V_17_3 : JestOporem E_pierscien8 0 4 2 := V_17_2

/-- **V-17.5** (l. 1547) „Każde ułożenie faz, które sprzyja jednemu wynikowi w B, ma swojego
bliźniaka, który sprzyja wynikowi przeciwnemu, i oba są równie prawdopodobne. Ich wkłady
znoszą się co do joty.”

MODEL (abstrakcyjny): skończony zbiór ułożeń, wagi `p`, odwracalne parowanie `τ` zachowujące wagę
i odczyt A, odwracające odczyt B. Wtedy korelacja `Σ p·A·B = 0` (więc i `S = 0`). -/
theorem V_17_5 {Ω : Type*} [Fintype Ω] (p A B : Ω → ℝ) (τ : Equiv.Perm Ω)
    (hp : ∀ ω, p (τ ω) = p ω) (hA : ∀ ω, A (τ ω) = A ω) (hB : ∀ ω, B (τ ω) = -B ω) :
    ∑ ω, p ω * A ω * B ω = 0 := by
  have h := Equiv.sum_comp τ (fun ω => p ω * A ω * B ω)
  simp only [hp, hA, hB, mul_neg, Finset.sum_neg_distrib] at h
  linarith

/-- **V-17.7** (l. 1551) Ramka „holonomia”: „W pierścieniu faz holonomia to skręt pętli: suma
przesunięć fazy na wszystkich połączeniach. Nie da się jej usunąć, zmieniając fazy w węzłach”.

Udowodnione: dla pierścienia `n` węzłów suma napięć `Σ (φ_{i+1} − φ_i − s_i)` wynosi `−Σ s_i`
niezależnie od faz `φ` w węzłach. -/
theorem V_17_7 {n : ℕ} [NeZero n] (φ s : Fin n → ℝ) :
    ∑ i, (φ (i + 1) - φ i - s i) = -∑ i, s i := by
  have h : ∑ i, φ (i + 1) = ∑ i, φ i :=
    Fintype.sum_equiv (Equiv.addRight 1) _ _ (fun _ => rfl)
  simp only [Finset.sum_sub_distrib, h]
  ring

/-- **V-17.8** (l. 1557) „Jeśli zegar tylko stoi obok sieci i niczego w niej nie dotyka, jego
nawinięcia nie zmieniają korelacji ani o włos. Rachunek pokazuje to dokładnie: wkład zegara
skraca się z wyniku.”

MODEL: wagi stanów sieci `p` i zegara `q` mnożą się (brak sprzężenia), obserwabla `f` zależy
tylko od sieci. Średnia `f` po całości = średnia po samej sieci, dla dowolnych wag zegara. -/
theorem V_17_8 {Ω C : Type*} [Fintype Ω] [Fintype C] (p : Ω → ℝ) (q : C → ℝ) (f : Ω → ℝ)
    (hq : ∑ c, q c ≠ 0) (hp : ∑ ω, p ω ≠ 0) :
    (∑ x : Ω × C, p x.1 * q x.2 * f x.1) / (∑ x : Ω × C, p x.1 * q x.2) =
      (∑ ω, p ω * f ω) / ∑ ω, p ω := by
  have h1 : ∑ x : Ω × C, p x.1 * q x.2 * f x.1 = (∑ ω, p ω * f ω) * ∑ c, q c := by
    rw [Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ => by ring
  have h2 : ∑ x : Ω × C, p x.1 * q x.2 = (∑ ω, p ω) * ∑ c, q c := by
    rw [Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [Finset.mul_sum]
  rw [h1, h2]
  field_simp

/-- **V-17.9** (l. 1559) „każde nawinięcie zegara dokręca pętlę o ćwierć obrotu … Cztery
nawinięcia to pełny obrót pętli i wszystko wraca. Arytmetyka modulo 4”.

Udowodnione: skręt po `n + 4` nawinięciach jest tym samym kątem co po `n`, więc każda
wielkość zależna tylko od skrętu (np. korelacja `g`) jest okresowa z okresem 4. (Liczby
4/2/0/2/4 to 📊.) -/
theorem V_17_9 (g : Real.Angle → ℝ) (n : ℕ) :
    ((((n + 4 : ℕ) : ℝ) * (π / 2) : ℝ) : Real.Angle) = (((n : ℝ) * (π / 2) : ℝ) : Real.Angle) ∧
    g ((((n + 4 : ℕ) : ℝ) * (π / 2) : ℝ)) = g (((n : ℝ) * (π / 2) : ℝ)) := by
  have h : ((((n + 4 : ℕ) : ℝ) * (π / 2) : ℝ) : Real.Angle) = (((n : ℝ) * (π / 2) : ℝ) : Real.Angle) := by
    rw [show (((n + 4 : ℕ) : ℝ) * (π / 2)) = n * (π / 2) + 2 * π by push_cast; ring,
      Real.Angle.coe_add, Real.Angle.coe_two_pi, add_zero]
  exact ⟨h, by rw [h]⟩

/-- **V-17.10a** (l. 1567) „W ósemce druga pętla nie ma żadnego wpływu na pomiar na pierwszej …
opis ósemki rozpada się na dwa niezależne kawałki.” — krok 1: druga pętla dotyka pierwszej w
jednym węźle `v`; jeśli jej wagi są niezmiennicze względem wspólnego obrotu wszystkich faz
(fazy w skończonej grupie `G`, np. `ZMod N`), to jej suma wag nie zależy od fazy w węźle `v`. -/
theorem V_17_10a {G : Type*} [AddCommGroup G] [Fintype G] {k : ℕ}
    (w : G → (Fin k → G) → ℝ) (hw : ∀ c v ω, w (v + c) (fun i => ω i + c) = w v ω) (v v' : G) :
    ∑ ω, w v ω = ∑ ω, w v' ω := by
  have hv' : v' = v + (v' - v) := by abel
  calc ∑ ω, w v ω = ∑ ω, w (v + (v' - v)) (fun i => ω i + (v' - v)) :=
        Finset.sum_congr rfl fun ω _ => (hw _ _ _).symm
    _ = ∑ ω, w (v + (v' - v)) ω :=
        Fintype.sum_equiv (Equiv.addRight (fun _ : Fin k => v' - v)) _ _ (fun _ => rfl)
    _ = ∑ ω, w v' ω := by rw [← hv']

/-- **V-17.10b** (l. 1567) krok 2: gdy suma wag drugiej pętli `Z₂` nie zależy od wspólnego
węzła, każda średnia obserwabli pierwszej pętli (z węzłem `v`) jest taka jak bez drugiej
pętli — wagi drugiej pętli (np. jej skręt) skracają się. -/
theorem V_17_10b {G Ω1 Ω2 : Type*} [Fintype G] [Fintype Ω1] [Fintype Ω2]
    (w1 : G → Ω1 → ℝ) (w2 : G → Ω2 → ℝ) (Z2 : ℝ) (hZ : ∀ v, ∑ ω, w2 v ω = Z2) (hZ0 : Z2 ≠ 0)
    (f : G → Ω1 → ℝ) (hN : ∑ v, ∑ ω1, w1 v ω1 ≠ 0) :
    (∑ v, ∑ ω1, ∑ ω2, w1 v ω1 * w2 v ω2 * f v ω1) / (∑ v, ∑ ω1, ∑ ω2, w1 v ω1 * w2 v ω2) =
      (∑ v, ∑ ω1, w1 v ω1 * f v ω1) / (∑ v, ∑ ω1, w1 v ω1) := by
  have h1 : ∀ v ω1, ∑ ω2, w1 v ω1 * w2 v ω2 * f v ω1 = Z2 * (w1 v ω1 * f v ω1) := by
    intro v ω1
    rw [← hZ v, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have h2 : ∀ v ω1, ∑ ω2, w1 v ω1 * w2 v ω2 = Z2 * w1 v ω1 := by
    intro v ω1
    rw [← hZ v, ← Finset.mul_sum, mul_comm]
  simp only [h1, h2, ← Finset.mul_sum]
  field_simp

/-- **V-17.12** (l. 1571) „W ósemce zachowywały się jak dwie niezależne monety … W ósemce
dokładnie zero [wspólnej informacji].”

MODEL: skręty `s₁, s₂` z wagami Boltzmanna, energia ósemki jest sumą energii pętli, więc waga
to iloczyn `w₁(s₁)·w₂(s₂)`. Udowodnione: łączny rozkład jest iloczynem rozkładów brzegowych
(niezależność, więc wspólna informacja = 0). (0,087 bitu w thecie to 📊.) -/
theorem V_17_12 {S1 S2 : Type*} [Fintype S1] [Fintype S2] (w1 : S1 → ℝ) (w2 : S2 → ℝ)
    (h1 : ∑ s, w1 s ≠ 0) (h2 : ∑ s, w2 s ≠ 0) (a : S1) (b : S2) :
    w1 a * w2 b / (∑ x : S1 × S2, w1 x.1 * w2 x.2) = (w1 a / ∑ s, w1 s) * (w2 b / ∑ s, w2 s) := by
  have : ∑ x : S1 × S2, w1 x.1 * w2 x.2 = (∑ s, w1 s) * ∑ s, w2 s := by
    rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
  rw [this]; field_simp

/-- **V-17.19** (l. 1605, przypis) „kiedy układ się zsynchronizował, różnice faz przestawały się
zmieniać i wskaźnik zamieniał się w stały zapis tego, skąd układ wystartował.”

MODEL: dwie fazy biegnące z tą samą częstością `ω` (synchronizacja). Ich różnica jest stała —
równa różnicy na starcie. -/
theorem V_17_19 (θ1 θ2 : ℝ → ℝ) (ω : ℝ) (h1 : ∀ t, HasDerivAt θ1 ω t)
    (h2 : ∀ t, HasDerivAt θ2 ω t) (t : ℝ) : θ1 t - θ2 t = θ1 0 - θ2 0 := by
  have hd : ∀ t, HasDerivAt (fun s => θ1 s - θ2 s) 0 t := by
    intro t
    have := (h1 t).sub (h2 t)
    rw [sub_self] at this
    exact this
  exact is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt)
    (fun t => (hd t).deriv) t 0

/-! ## Rozdział 18. Kliknięcie -/

/-- **V-18.5** (l. 1635) „Gdy ten zapis potem wymazywałem i rozdzielałem kliknięcia na dwie
grupy, w każdej grupie prążki wracały, przesunięte względem siebie.” — tło matematyczne (fala):
natężenia dwóch grup `|a + b|²` i `|a − b|²` mają przeciwne człony interferencyjne
`±2 Re(a b̄)` i sumują się do `2(|a|² + |b|²)` — bez prążków. (Sam wynik modelu to 📊.) -/
theorem V_18_5 (a b : ℂ) :
    Complex.normSq (a + b) = Complex.normSq a + Complex.normSq b + 2 * (a * (starRingEnd ℂ) b).re ∧
    Complex.normSq (a - b) = Complex.normSq a + Complex.normSq b - 2 * (a * (starRingEnd ℂ) b).re ∧
    Complex.normSq (a + b) + Complex.normSq (a - b) = 2 * (Complex.normSq a + Complex.normSq b) := by
  refine ⟨Complex.normSq_add a b, Complex.normSq_sub a b, ?_⟩
  rw [Complex.normSq_add, Complex.normSq_sub]; ring

/-- **V-18.6** (l. 1637) „Podwoiłem siłę fali, a kliknięć zrobiło się cztery razy więcej: 39,
potem 157, potem 628 … (sprawdziłem, że te trzy liczby trzymają się kwadratu)”.

MODEL + NUM: energia pochłonięta ∝ (amplituda)², więc `(2a)² = 4a²`; stosunki
157/39 ≈ 4,03 i 628/157 = 4 dokładnie. -/
theorem V_18_6 :
    (∀ a : ℝ, (2 * a) ^ 2 = 4 * a ^ 2) ∧ (4.02 : ℚ) < 157 / 39 ∧ (157 / 39 : ℚ) < 4.03 ∧
    (628 : ℚ) / 157 = 4 :=
  ⟨fun a => by ring, by norm_num, by norm_num, by norm_num⟩

/-- **V-18.9** (l. 1645) „Mój detektor klikał w każdym oknie średnio 4,908 razy. Współczynnik
Fano wyszedł 0,0171 … W praktyce w każdym oknie były cztery albo pięć kliknięć, nigdy dwa, nigdy
osiem. (te dwie liczby, średnia i Fano, zgadzają się ze sobą właśnie przy takim rozkładzie)”

Twierdzenie: dla DOWOLNEGO rozkładu liczb całkowitych o średniej `μ`:
`Var = Σ p·(x−4)(x−5) + (μ−4)(5−μ)`, więc `Var ≥ (μ−4)(5−μ)` (równość tylko dla rozkładu na
{4, 5}), a łączne prawdopodobieństwo wartości spoza {4, 5} ≤ `(Var − (μ−4)(5−μ))/2`. -/
theorem V_18_9 (s : Finset ℤ) (p : ℤ → ℝ) (hp : ∀ x ∈ s, 0 ≤ p x) (h1 : ∑ x ∈ s, p x = 1)
    (μ : ℝ) (hμ : ∑ x ∈ s, p x * x = μ) :
    (μ - 4) * (5 - μ) ≤ ∑ x ∈ s, p x * ((x : ℝ) - μ) ^ 2 ∧
    ∑ x ∈ s.filter (fun x => x ≠ 4 ∧ x ≠ 5), p x ≤
      (∑ x ∈ s, p x * ((x : ℝ) - μ) ^ 2 - (μ - 4) * (5 - μ)) / 2 := by
  have key : ∑ x ∈ s, p x * ((x : ℝ) - μ) ^ 2 =
      ∑ x ∈ s, p x * (((x : ℝ) - 4) * ((x : ℝ) - 5)) + (μ - 4) * (5 - μ) := by
    have e : ∀ x ∈ s, p x * ((x : ℝ) - μ) ^ 2 = p x * (((x : ℝ) - 4) * ((x : ℝ) - 5)) +
        ((μ - 4) * (5 - μ) * p x + ((9 - 2 * μ) * (p x * x) + (2 * μ ^ 2 - 9 * μ) * p x)) := by
      intro x _; ring
    rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, h1, hμ]
    ring
  have int2 : ∀ x : ℤ, 2 * (if x ≠ 4 ∧ x ≠ 5 then (1 : ℝ) else 0) ≤ ((x : ℝ) - 4) * ((x : ℝ) - 5) := by
    intro x
    have : ((x : ℝ) - 4) * ((x : ℝ) - 5) = (((x - 4) * (x - 5) : ℤ) : ℝ) := by push_cast; ring
    rw [this]
    split_ifs with h
    · have : (2 : ℤ) ≤ (x - 4) * (x - 5) := by
        rcases le_or_gt x 3 with h3 | h3
        · nlinarith
        · have : 6 ≤ x := by omega
          nlinarith
      exact_mod_cast (by linarith : (2 : ℤ) * 1 ≤ (x - 4) * (x - 5))
    · have : (0 : ℤ) ≤ (x - 4) * (x - 5) := by
        rcases le_or_gt x 4 with h4 | h4
        · nlinarith
        · nlinarith
      exact_mod_cast (by linarith : (2 : ℤ) * 0 ≤ (x - 4) * (x - 5))
  have hsum : 2 * ∑ x ∈ s.filter (fun x => x ≠ 4 ∧ x ≠ 5), p x ≤
      ∑ x ∈ s, p x * (((x : ℝ) - 4) * ((x : ℝ) - 5)) := by
    rw [Finset.sum_filter, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro x hx
    have := mul_le_mul_of_nonneg_left (int2 x) (hp x hx)
    split_ifs at this ⊢ with h <;> nlinarith
  have hnn : 0 ≤ ∑ x ∈ s.filter (fun x => x ≠ 4 ∧ x ≠ 5), p x :=
    Finset.sum_nonneg fun x hx => hp x (Finset.mem_filter.mp hx).1
  constructor <;> [skip; skip]
  · rw [key]; linarith
  · rw [key]; linarith

/-- **V-18.9b** (l. 1645) liczby: przy średniej 4,908 najmniejszy możliwy Fano to
`0,092·0,908/4,908 ≈ 0,01702 < 0,0171`; przy Fano 0,0171 okna spoza {4, 5} to łącznie mniej niż
0,02% (więc „w praktyce” 4 albo 5 — dosłowne „nigdy” z tych dwóch liczb nie wynika);
`1/0,0171 ≈ 58,5` („prawie sześćdziesiąt razy”). -/
theorem V_18_9b :
    (0.01702 : ℝ) < (4.908 - 4) * (5 - 4.908) / 4.908 ∧
    (4.908 - 4) * (5 - 4.908) / 4.908 < (0.0171 : ℝ) ∧
    (0.0171 * 4.908 - (4.908 - 4) * (5 - 4.908)) / 2 < (0.0002 : ℝ) ∧
    (58 : ℝ) < 1 / 0.0171 ∧ 1 / (0.0171 : ℝ) < 59 := by
  norm_num

/-- **V-18.11** (l. 1653) „Moje dwa detektory, każdy ze swoim rejestrem, dostały po połowie
porcji. Wyszło: w jednej czwartej prób nie kliknął żaden, w połowie dokładnie jeden, a w jednej
czwartej oba … (dwa rejestry, każdy ze swoim przypadkowym stanem startowym i połową potrzebnej
energii)”.

MODEL: stan rejestru `u ∈ [0,1)` (ułamek obrotu), jednostajny i niezależny dla obu rejestrów
(miara Lebesgue’a na kwadracie); pół porcji klika, gdy `u + ½ ≥ 1`. Udowodnione: P(oba) = 1/4,
P(żaden) = 1/4, P(dokładnie jeden) = 1/2. -/
theorem V_18_11 :
    {u : ℝ | u ∈ Set.Ico 0 1 ∧ 1 ≤ u + 1 / 2} = Set.Ico (1 / 2) 1 ∧
    (volume.prod volume) (Set.Ico (1 / 2 : ℝ) 1 ×ˢ Set.Ico (1 / 2 : ℝ) 1) = ENNReal.ofReal (1 / 4) ∧
    (volume.prod volume) (Set.Ico (0 : ℝ) (1 / 2) ×ˢ Set.Ico (0 : ℝ) (1 / 2)) = ENNReal.ofReal (1 / 4) ∧
    (volume.prod volume) (Set.Ico (0 : ℝ) (1 / 2) ×ˢ Set.Ico (1 / 2 : ℝ) 1) +
      (volume.prod volume) (Set.Ico (1 / 2 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) (1 / 2)) = ENNReal.ofReal (1 / 2) := by
  have hh : ENNReal.ofReal (1 / 2) * ENNReal.ofReal (1 / 2) = ENNReal.ofReal (1 / 4) := by
    rw [← ENNReal.ofReal_mul (by norm_num)]; norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext u; simp only [Set.mem_setOf_eq, Set.mem_Ico]; constructor
    · rintro ⟨⟨_, h2⟩, h3⟩; exact ⟨by linarith, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨by linarith, h2⟩, by linarith⟩
  · rw [Measure.prod_prod, Real.volume_Ico]; norm_num; rw [← ENNReal.ofReal_mul (by norm_num)]; norm_num
  · rw [Measure.prod_prod, Real.volume_Ico]; norm_num; rw [← ENNReal.ofReal_mul (by norm_num)]; norm_num
  · rw [Measure.prod_prod, Measure.prod_prod, Real.volume_Ico, Real.volume_Ico]
    norm_num
    rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num

/-- **V-18.12** (l. 1659) „Detektor A kliknął 100 161 razy, detektor B 99 839 razy. Podwójnych
kliknięć: zero. Prób bez kliknięcia: zero.” — zgodność z 200 000 prób. -/
theorem V_18_12 : 100161 + 99839 = 200000 := by norm_num

/-- **V-18.13** (l. 1671, 1673) „Jeśli grzbiet leży dokładnie w środku, a kulka startuje z
równym prawdopodobieństwem z każdego miejsca, to każda dolina wygra w połowie prób … jeśli
kulka startuje z równym prawdopodobieństwem w każdym miejscu, a grzbiet stoi tam, gdzie go
postawiłem, to A wygrywa dokładnie tak często, jaki ma udział energii.”

MODEL: start jednostajny na zboczu `[0,1]`, basen A = `[1 − w, 1]` (grzbiet w `1 − w`).
Udowodnione: P(A) = `w` dla każdego położenia grzbietu (dla `w = ½`: połowa); przesunięcie grzbietu
w lewo (większe `w`) nie zmniejsza częstości. Czyli częstość = położenie progu — cokolwiek
ustawimy (to jest też treść l. 1677 „Zostało wpisane w próg”). -/
theorem V_18_13 :
    (∀ w : ℝ, volume (Set.Icc (1 - w) 1) = ENNReal.ofReal w) ∧
    volume (Set.Icc (1 - 1 / 2 : ℝ) 1) = ENNReal.ofReal (1 / 2) ∧
    (∀ w w' : ℝ, w ≤ w' → volume (Set.Icc (1 - w) 1) ≤ volume (Set.Icc (1 - w') 1)) := by
  have h : ∀ w : ℝ, volume (Set.Icc (1 - w) 1) = ENNReal.ofReal w := by
    intro w; rw [Real.volume_Icc]; ring_nf
  refine ⟨h, h _, fun w w' hw => ?_⟩
  rw [h, h]; exact ENNReal.ofReal_le_ofReal hw

/-- **V-18.16** (l. 1687) „A gdy kulka nie startowała równomiernie, przy udziale energii
25 procent A klikał w 34,6 procentach prób … Energia ta sama, częstość dowolna.”

MODEL (przykład): grzbiet ustawiony „właściwie” dla udziału 25% (basen A = `[0,75; 1]`), ale start
nie jest jednostajny (np. zawsze w 0,9): wtedy A wygrywa zawsze, a nie w 25%. Konkretna liczba
34,6% to 📊 z innego rozkładu startów. -/
theorem V_18_16 :
    (Measure.dirac (0.9 : ℝ)) (Set.Icc (1 - 0.25) 1) = 1 ∧
    volume (Set.Icc (1 - 0.25 : ℝ) 1) = ENNReal.ofReal 0.25 := by
  refine ⟨Measure.dirac_apply_of_mem ⟨by norm_num, by norm_num⟩, ?_⟩
  rw [Real.volume_Icc]; norm_num

end LekcjaModulo.Czesc5

open LekcjaModulo.Czesc5 in
section
#print axioms V_0_1
#print axioms V_0_1b
#print axioms V_0_2
#print axioms V_0_3
#print axioms V_15_1
#print axioms V_15_3
#print axioms V_15_5
#print axioms V_15_7a
#print axioms V_15_7b
#print axioms V_15_7b_kroki
#print axioms V_15_7c
#print axioms V_15_7c_kroki
#print axioms V_15_7e
#print axioms V_16_1
#print axioms V_16_2
#print axioms V_16_4
#print axioms V_16_5
#print axioms V_16_6
#print axioms V_16_7
#print axioms V_16_8
#print axioms V_16_10
#print axioms V_17_0
#print axioms V_17_1
#print axioms V_17_2
#print axioms V_17_3
#print axioms V_17_5
#print axioms V_17_7
#print axioms V_17_8
#print axioms V_17_9
#print axioms V_17_10a
#print axioms V_17_10b
#print axioms V_17_11
#print axioms V_17_12
#print axioms V_17_19
#print axioms V_18_5
#print axioms V_18_6
#print axioms V_18_9
#print axioms V_18_9b
#print axioms V_18_11
#print axioms V_18_12
#print axioms V_18_13
#print axioms V_18_16
end
