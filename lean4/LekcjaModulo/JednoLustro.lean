/-
# Jedno lustro — cena modelu wagi historii, trzy odczyty pętli, filtr, kratka i sfera
(rozdz. 14 i 23, epilog i dodatek B „Lekcji modulo”, 22.11.2026)

Siedem bloków. Wszystkie mówią o tym samym lustrze, czyli o zamianie dwóch obiegów (dwóch faz,
dwóch promieni); lustro stoi przy równych promieniach, czyli przy kącie mieszania ⅛ obrotu.

**1. Cena modelu z dodatku B = granica Halla–Branciarda** (rozdz. 14, rys. 14.2 i akapit
o cenie; dodatek B, „Model wagi historii”). Model: 16 wartości λ = (2k+1)/32 obrotu, lampka
świeci plus, gdy λ różni się od kąta pudełka o mniej niż ¼ obrotu; Ania 0 i ¼, Bartek ⅛ i ⅞
obrotu; s = −1 dla pary (1, 1); waga historii p(λ)·(1 + κ·s·A·B), źródło jednostajne. Definicje
lampek, znaku i wagi są te same co w `Petla/P4.lean` (`P4.lA`, `P4.lB`, `P4.sg`, `P4.wg`,
`P4.unif`), tu z κ rzeczywistym (`dodB_model_P4`: przy κ wymiernym to dokładnie model z P4).
* (a) Fakt skończony (`decide`): w każdym z 4 kontekstów dokładnie 12 wartości λ ma s·A·B = +1
  (`dodB_dobre_12`), a każda λ ma s·A·B = +1 dokładnie w 3 kontekstach z 4
  (`dodB_kazda_lambda_3`).
* (b) Wniosek: przy kontekście losowanym z prawdopodobieństwem ¼ rozkład brzegowy λ jest
  jednostajny (1/16), a w kontekście „dobre” λ ważą razem P = 12(1 + κ)/(8(2 + κ)), „złe”
  Q = 1 − P (`dodB_rozklad`).
* (c) Cena, czyli wspólna informacja λ i kontekstu w bitach (zapis jak w `P7.DB_38_info_petla`):
  I(κ) = 4 − H_ctx = 2 − h(Q) − P·log₂3, a przy S(κ) = 4(1 + 2κ)/(2 + κ) jest Q = (4 − S)/8,
  P = (4 + S)/8, więc I(κ) = I_R(S(κ)) = 2 − h((4 − S)/8) − ((4 + S)/8)·log₂3
  (`dodB_cena_eq_HB`, dla 0 ≤ κ ≤ 1; przy κ = 1 działa konwencja 0·log 0 = 0, bo w Mathlib
  `logb 2 0 = 0`). Wnioski: κ = 0 daje cenę 0 (`dodB_cena_kappa0`), κ = 1 daje 2 − log₂3
  (`dodB_cena_kappa1`); dla κ wymiernego cena to I_R w punkcie S = `P4.Sbell P4.unif κ` z
  `IV_14_20_petla` (`dodB_cena_S`); zdanie `P7.DB_38_info_petla` wynika z ogólnego wzoru
  (`dodB_daje_DB_38`); rozkład ustawień przy danej λ ma kształt optymalnego modelu z tabeli I
  u Halla i Branciarda (`dodB_jak_HB`): jedna para ustawień z wagą p = (1 − κ)/(2(2 + κ)), trzy
  po (1 − p)/3, i S = 4 − 8p. U nich λ ma cztery wartości; tu każda z nich jest rozszczepiona na
  cztery kopie (4 „złe” λ w każdym kontekście), co wspólnej informacji nie zmienia.
  **Co to znaczy w książce.** Na pytanie z rozdz. 14 („Czy mój model płaci tu najmniej, jak się
  da …” 🧱, szkic.md l. 1736) model z dodatku B odpowiada: tak. W każdym punkcie S od 2 do 4
  płaci dokładnie najmniejszą cenę znaną dla modeli, w których rozkład ukrytego stanu zależy od
  ustawień „wstecz” (wstecznoprzyczynowych, ang. *retrocausal*): I_R(S), wzory (29)–(30) z pracy
  M. J. W. Hall, C. Branciard, *Measurement-dependence cost for Bell nonlocality: causal versus
  retrocausal models*, Phys. Rev. A 102, 052228 (2020), arXiv:2007.11903 ✅. Dla porównania
  u nich przy S = 2√2: I_R ≈ 0,046 bitu (wzór 31), dla modeli przyczynowych ≈ 0,080 bitu
  (wzór 45; numeracja wzorów według wersji arXiv).
  Liczby ≈ 1,8 bitu z rozdz. 14 pochodzą z innego modelu (waga historii trzech faz) i tego
  twierdzenia nie dotyczą.

**2. Mapa znaku (Sheppard)** (rozdz. 14, rys. 14.3e): (2/π)·arcsin(cos θ) = 1 − 2θ/π na [0, π]
(`sheppard_cos_trojkat`); znaki sum zamieniają kosinus par w trójkąt gotowego planu. Przy ⅛ obrotu
(2/π)·arcsin(1/√2) = ½, więc kwantowe 2√2 daje w odczycie znaków dokładnie 2
(`sheppard_cirelson_do_planu`). Źródło: W. F. Sheppard, *On the application of the theory of
error to cases of normal distribution and normal correlation*, Phil. Trans. R. Soc. A 192 (1899)
101–167 ⟦źr.: strony sprawdzić⟧ (dla par gaussowskich E[sgn X · sgn Y] = (2/π)·arcsin ρ).

**3. Jedna pętla, trzy odczyty, lustro ⅛ obrotu** (rozdz. 14, „Jedna pętla, trzy odczyty”,
rys. 14.3b i 14.3d; epilog, widok siódmy). Przy niezgodności ⅛ obrotu odczyt progowy daje 1,
rzut na oś √2/2, trójkąt ½, więc cztery ogniwa dają 4, 2√2 i 2 (`trzy_odczyty`; cała pętla Ani
i Bartka z kątami 0, ¼, ⅛, ⅞ obrotu: `trzy_odczyty_petla`; trzeci odczyt to mapa znaku drugiego:
`trojkat_eq_sheppard`). Na [0, π/2] cos θ = sin θ tylko przy θ = π/4 (`lustro_punkt_staly`);
(4 cos θ)² + (4 sin θ)² = 16, więc lustro θ ↦ π/2 − θ (zamiana części widocznej ogniwa
z ukrytą) przenosi S w √(16 − S²) (`lustro_S`), a jedynym punktem stałym jest S = 2√2
(`lustro_S_punkt_staly`).

**4. Filtr = aberracja** (rozdz. 23, ramka „Jedna sfera”). Filtr, który jedną fazę przepuszcza
k razy słabiej (tg χ′ = k·tg χ), zmienia cos 2χ wzorem aberracji
cos 2χ′ = (cos 2χ + β)/(1 + β·cos 2χ), β = (1 − k²)/(1 + k²) (`filtr_aberracja`: czysta algebra
dla dowolnych t, k ∈ ℝ, bez założeń t, k ≥ 0; `filtr_aberracja_kat`: wersja z kątami).
cos 2χ = tanh ζ przy ζ = ln(R₁/R₂) (`kat_mieszania_szybkosc`); 2√(1 + sin²2χ) = 2√(2 − cos²2χ)
(`bell_pary_v`); liczby z ramki (`ramka_liczby`: 3 : 1 ↔ 4/5 = ½ ⊕ ½ ↔ 2√(34)/5, para 1/16
obrotu ↔ 2√(3/2), filtr k = 1 + √2 ↔ β = −1/√2 ↔ 2√2). Źródła: F. Verstraete, J. Dehaene,
B. De Moor, *Local filtering operations on two qubits*, Phys. Rev. A 64, 010101(R) (2001)
(filtry na parze kubitów to transformacje Lorentza jej tabeli zgodności) ✅; R. Penrose,
*The apparent shape of a relativistically moving sphere*, Proc. Cambridge Philos. Soc. 55 (1959)
137–139 (ruch obserwatora działa na niebie jak przekształcenie zachowujące okręgi) ✅; wzór
2√(1 + sin²2χ): R., P. i M. Horodeccy (1995) ✅.

**5. Kratka dualna w 2D to ta sama kratka obrócona o ćwierć obrotu** (epilog „Jedno lustro”,
widok piąty): (B⁻¹)ᵀ = (det B)⁻¹·(J·B·Jᵀ), J = !![0, −1; 1, 0] (`dualna_obrocona`; J to ćwierć
obrotu: `J_cwierc_obrotu`). Jᵀ ma wpisy całkowite i wyznacznik 1, więc J·B·Jᵀ i J·B rozpinają tę
samą kratkę: kratka dualna to kratka B obrócona o ćwierć obrotu i przeskalowana przez 1/det B.
W Mathlib wzór zachodzi nawet przy det B = 0 (obie strony są wtedy zerem); założenie det B ≠ 0
jest potrzebne do drugiej części: nowa baza B* jest dualna do B, iloczyny skalarne jej wektorów
z wektorami B dają macierz jednostkową, (B*)ᵀ·B = 1.

**6. Zamiana faz w S³ to obrót** (epilog, widoki szósty i siódmy; rozdz. 15a, lustro dwóch
promieni). Permutacja (x₁, x₂, x₃, x₄) ↦ (x₃, x₄, x₁, x₂), czyli (z₁, z₂) ↦ (z₂, z₁) przy
z₁ = x₁ + i·x₂, z₂ = x₃ + i·x₄, ma Pᵀ·P = 1 i det P = 1 (obrót z SO(4)) i przenosi torus
|z₁|² = c², |z₂|² = s² w torus |z₁|² = s², |z₂|² = c² (`zamiana_faz_obrot`). W miejscu zostaje
tylko torus równych promieni c = s, torus Clifforda (`zamiana_faz_punkt_staly`).

**7. Lorentz z SL(2, ℂ)** (rozdz. 23, ramka „Jedna sfera”): det(A·X·Aᴴ) = det X przy det A = 1
(`det_lorentz`); macierz hermitowska X = (x₀ + x₃, x₁ − i·x₂; x₁ + i·x₂, x₀ − x₃) ma
det X = x₀² − x₁² − x₂² − x₃² (`det_minkowski`); każda macierz hermitowska 2×2 ma taką postać
(`hermitowska_Xh`), więc A ∈ SL(2, ℂ) przenosi czterowektor w czterowektor o tej samej formie
Minkowskiego (`lorentz_SL2C`). SL(2, ℂ) jako podwójne pokrycie grupy Lorentza: É. Cartan (1913),
B. L. van der Waerden (1929) ✅; na niebie: Penrose (1959) ✅.

**Czego tu NIE dowodzimy:** (a) że I_R(S) jest najmniejszą ceną wszystkich modeli
wstecznoprzyczynowych — to twierdzenie Halla i Branciarda; tu tylko to, że model z dodatku B tę
cenę osiąga, w każdym κ ∈ [0, 1]; (b) twierdzenia Shepparda o parach gaussowskich ani tego, że
znaki sum wielu par kwantowych dają trójkąt — tylko tożsamość trygonometryczną; (c) że lokalny
filtr działa na całej tabeli zgodności pary jak transformacja Lorentza (Verstraete–Dehaene–De
Moor) — tylko wzór aberracji dla kąta mieszania; (d) że SL(2, ℂ) → grupa Lorentza jest podwójnym
pokryciem (na, jądro ±1) — tylko zachowanie formy Minkowskiego; (e) spójności SO(4), czyli tego,
że do P da się dojść od identyczności ciągiem obrotów.

Zasada 11: bez `Float`; arytmetyka dokładna (ℝ, ℂ, ℤ z dowodami; π, √2 i log₂3 jako dokładne
wyrażenia). Bez `sorry`, `admit`, własnych `axiom`, `native_decide`; fakty skończone przez
`decide`. Cudze pliki Lean nie są edytowane; `Petla/P4.lean` jest tylko importowany (definicje
modelu i `S_unif`). Na końcu `#print axioms`.
-/
import LekcjaModulo.Petla.P4
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Hermitian

/-!
# Jedno lustro

Cena modelu wagi historii (= granica Halla–Branciarda), mapa znaku Shepparda, trzy odczyty jednej
pętli i lustro ⅛ obrotu, filtr = aberracja, kratka dualna obrócona o ćwierć obrotu, zamiana faz
w S³ jako obrót, Lorentz z SL(2, ℂ). Opis i źródła: komentarz na górze pliku.
-/

set_option autoImplicit false

open Real
open scoped Matrix

namespace LekcjaModulo.JednoLustro

open LekcjaModulo.Petla

/-! ## 1. Cena modelu z dodatku B = granica Halla–Branciarda -/

section CenaModelu

/-- Iloczyn znaków `s·A·B` w kontekście (przyciskach) `(x, y)` przy ukrytej fazie
`λ = (2k+1)/32` obrotu (to samo co `P7.tAB`). -/
def znak (x y : Bool) (k : Fin 16) : ℤ := P4.sg x y * P4.lA x k * P4.lB y k

lemma znak_pm (x y : Bool) (k : Fin 16) : znak x y k = 1 ∨ znak x y k = -1 := by
  revert x y k; decide

/-- **(a) Dwanaście dobrych λ w każdym kontekście** (fakt skończony): w każdym z czterech
kontekstów dokładnie 12 z 16 wartości λ ma `s·A·B = +1`. -/
theorem dodB_dobre_12 :
    ∀ x y : Bool, (Finset.univ.filter (fun k : Fin 16 => znak x y k = 1)).card = 12 := by
  decide

lemma dodB_zle_4 :
    ∀ x y : Bool, (Finset.univ.filter (fun k : Fin 16 => ¬ znak x y k = 1)).card = 4 := by
  decide

/-- **(a) Każda λ dobra w trzech kontekstach z czterech** (fakt skończony). -/
theorem dodB_kazda_lambda_3 :
    ∀ k : Fin 16, (Finset.univ.filter (fun c : Bool × Bool => znak c.1 c.2 k = 1)).card = 3 := by
  decide

lemma dodB_zly_1 :
    ∀ k : Fin 16, (Finset.univ.filter (fun c : Bool × Bool => ¬ znak c.1 c.2 k = 1)).card = 1 := by
  decide

/-- Suma po λ dowolnej funkcji znaku: 12 razy wartość przy `+1`, 4 razy przy `−1`. -/
lemma suma_po_lambda (f : ℤ → ℝ) (x y : Bool) :
    ∑ k, f (znak x y k) = 12 * f 1 + 4 * f (-1) := by
  have h : ∀ k, f (znak x y k) = if znak x y k = 1 then f 1 else f (-1) := by
    intro k; rcases znak_pm x y k with h | h <;> simp [h]
  simp only [h]
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, dodB_dobre_12, dodB_zle_4]
  simp only [nsmul_eq_mul]; push_cast; ring

/-- Suma po kontekstach dowolnej funkcji znaku: 3 razy wartość przy `+1`, raz przy `−1`. -/
lemma suma_po_kontekstach (f : ℤ → ℝ) (k : Fin 16) :
    ∑ x : Bool, ∑ y : Bool, f (znak x y k) = 3 * f 1 + f (-1) := by
  rw [← Fintype.sum_prod_type' (fun x y => f (znak x y k))]
  have h : ∀ c : Bool × Bool,
      f (znak c.1 c.2 k) = if znak c.1 c.2 k = 1 then f 1 else f (-1) := by
    intro c; rcases znak_pm c.1 c.2 k with h | h <;> simp [h]
  simp only [h]
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, dodB_kazda_lambda_3, dodB_zly_1]
  simp only [nsmul_eq_mul]; push_cast; ring

/-- Waga historii przy źródle jednostajnym (`p(λ) = 1/16`), siła wagi κ rzeczywista. -/
noncomputable def waga (κ : ℝ) (x y : Bool) (k : Fin 16) : ℝ := 1 / 16 * (1 + κ * znak x y k)

/-- Rozkład λ w kontekście `(x, y)`: waga historii podzielona przez sumę wag. -/
noncomputable def pw (κ : ℝ) (x y : Bool) (k : Fin 16) : ℝ := waga κ x y k / ∑ k', waga κ x y k'

lemma suma_waga (κ : ℝ) (x y : Bool) : ∑ k, waga κ x y k = (2 + κ) / 2 := by
  have := suma_po_lambda (fun t => 1 / 16 * (1 + κ * t)) x y
  simp only [waga]
  rw [this]; push_cast; ring

lemma pw_wzor {κ : ℝ} (hκ : 0 ≤ κ) (x y : Bool) (k : Fin 16) :
    pw κ x y k = (1 + κ * znak x y k) / (8 * (2 + κ)) := by
  have h2 : (2 + κ) ≠ 0 := by positivity
  rw [pw, suma_waga, waga]; field_simp; ring

/-- **Model z P4:** przy κ wymiernym rozkład `pw` to dokładnie unormowana waga `P4.wg P4.unif`
z `IV_14_20_petla` i `DB_38_info_petla`. -/
theorem dodB_model_P4 (κ : ℚ) (x y : Bool) (k : Fin 16) :
    ((P4.wg P4.unif κ x y k : ℚ) : ℝ) / ∑ k', ((P4.wg P4.unif κ x y k' : ℚ) : ℝ) =
      pw κ x y k := by
  have hw : ∀ k, ((P4.wg P4.unif κ x y k : ℚ) : ℝ) = waga κ x y k := by
    intro k; unfold P4.wg P4.unif waga znak; push_cast; ring
  simp only [hw, pw]

/-- Łączna waga „dobrych” λ w kontekście: `P = 12(1 + κ)/(8(2 + κ))`. -/
noncomputable def Pdobre (κ : ℝ) : ℝ := 12 * (1 + κ) / (8 * (2 + κ))

/-- Łączna waga „złych” λ w kontekście: `Q = 1 − P`. -/
noncomputable def Qzle (κ : ℝ) : ℝ := 1 - Pdobre κ

/-- **(b) Rozkład brzegowy jednostajny, P i Q w kontekście.** Dla `0 ≤ κ ≤ 1`: `pw` jest
rozkładem (nieujemny, suma 1); przy kontekście losowanym z prawdopodobieństwem ¼ rozkład
brzegowy λ to 1/16; „dobre” λ (`s·A·B = +1`) ważą w kontekście razem `P`, „złe” razem `Q`;
każda dobra waży `a = P/12`, każda zła `b = Q/4`. -/
theorem dodB_rozklad {κ : ℝ} (h0 : 0 ≤ κ) (h1 : κ ≤ 1) :
    (∀ x y k, 0 ≤ pw κ x y k) ∧ (∀ x y, ∑ k, pw κ x y k = 1) ∧
    (∀ k, ∑ x : Bool, ∑ y : Bool, 1 / 4 * pw κ x y k = 1 / 16) ∧
    (∀ x y, ∑ k ∈ Finset.univ.filter (fun k => znak x y k = 1), pw κ x y k = Pdobre κ) ∧
    (∀ x y, ∑ k ∈ Finset.univ.filter (fun k => znak x y k = -1), pw κ x y k = Qzle κ) ∧
    Pdobre κ = 12 * ((1 + κ) / (8 * (2 + κ))) ∧ Qzle κ = 4 * ((1 - κ) / (8 * (2 + κ))) := by
  have h2 : (2 + κ) ≠ 0 := by positivity
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y k
    rw [pw_wzor h0]
    apply div_nonneg _ (by positivity)
    rcases znak_pm x y k with h | h <;> rw [h] <;> push_cast <;> linarith
  · intro x y
    simp only [pw_wzor h0]
    rw [suma_po_lambda (fun t => (1 + κ * t) / (8 * (2 + κ)))]
    field_simp; push_cast; ring
  · intro k
    simp only [pw_wzor h0]
    rw [suma_po_kontekstach (fun t => 1 / 4 * ((1 + κ * t) / (8 * (2 + κ))))]
    field_simp; push_cast; ring
  · intro x y
    have : ∀ k ∈ Finset.univ.filter (fun k => znak x y k = 1),
        pw κ x y k = (1 + κ) / (8 * (2 + κ)) := by
      intro k hk; rw [pw_wzor h0, (Finset.mem_filter.mp hk).2]; push_cast; ring
    rw [Finset.sum_congr rfl this, Finset.sum_const, dodB_dobre_12, nsmul_eq_mul, Pdobre]
    push_cast; ring
  · intro x y
    have hc : (Finset.univ.filter (fun k : Fin 16 => znak x y k = -1)).card = 4 := by
      revert x y; decide
    have : ∀ k ∈ Finset.univ.filter (fun k => znak x y k = -1),
        pw κ x y k = (1 - κ) / (8 * (2 + κ)) := by
      intro k hk; rw [pw_wzor h0, (Finset.mem_filter.mp hk).2]; push_cast; ring
    rw [Finset.sum_congr rfl this, Finset.sum_const, hc, nsmul_eq_mul, Qzle, Pdobre]
    field_simp; push_cast; ring
  · unfold Pdobre; ring
  · unfold Qzle Pdobre; field_simp; ring

/-- Entropia binarna w bitach: `h(q) = −q·log₂q − (1 − q)·log₂(1 − q)` (wzór 30 u Halla
i Branciarda); konwencja `0·log 0 = 0` działa sama, bo w Mathlib `logb 2 0 = 0`. -/
noncomputable def Hbin (q : ℝ) : ℝ := -q * logb 2 q - (1 - q) * logb 2 (1 - q)

/-- Entropia λ w kontekście (ta sama w każdym z czterech): `H_ctx = −12·a·log₂a − 4·b·log₂b`,
`a = P/12`, `b = Q/4`. -/
noncomputable def Hctx (κ : ℝ) : ℝ :=
  -12 * (Pdobre κ / 12) * logb 2 (Pdobre κ / 12) - 4 * (Qzle κ / 4) * logb 2 (Qzle κ / 4)

/-- `S` modelu przy źródle jednostajnym: `S(κ) = 4(1 + 2κ)/(2 + κ)` (`P4.S_unif`). -/
noncomputable def Smodel (κ : ℝ) : ℝ := 4 * (1 + 2 * κ) / (2 + κ)

/-- **Granica Halla–Branciarda** dla modeli wstecznoprzyczynowych (ich wzór 29):
`I_R(S) = 2 − h((4 − S)/8) − ((4 + S)/8)·log₂3`. -/
noncomputable def IR (S : ℝ) : ℝ := 2 - Hbin ((4 - S) / 8) - (4 + S) / 8 * logb 2 3

/-- **Cena modelu:** wspólna informacja (w bitach) ukrytej fazy λ i kontekstu `(x, y)`, gdy
kontekst losowany jest z prawdopodobieństwem ¼: `Σ p(x,y,λ)·log₂(p(x,y,λ)/(p(x,y)·p(λ)))`,
zapisana tak samo jak w `P7.DB_38_info_petla`. -/
noncomputable def cena (κ : ℝ) : ℝ :=
  ∑ x : Bool, ∑ y : Bool, ∑ k : Fin 16,
    (1 / 4 * pw κ x y k) *
      logb 2 ((1 / 4 * pw κ x y k) / (1 / 4 * ∑ x' : Bool, ∑ y' : Bool, 1 / 4 * pw κ x' y' k))

lemma logb2_4 : logb 2 4 = 2 := by
  rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.logb_pow, Real.logb_self_eq_one one_lt_two]
  norm_num

lemma logb2_16 : logb 2 16 = 4 := by
  rw [show (16 : ℝ) = 2 ^ (4 : ℕ) by norm_num, Real.logb_pow, Real.logb_self_eq_one one_lt_two]
  norm_num

lemma logb2_12 : logb 2 12 = 2 + logb 2 3 := by
  rw [show (12 : ℝ) = 4 * 3 by norm_num, Real.logb_mul (by norm_num) (by norm_num), logb2_4]

/-- `x·log₂(c·x) = x·log₂c + x·log₂x` dla każdego `x` (przy `x = 0` obie strony to 0). -/
lemma mul_logb_mul {c : ℝ} (hc : c ≠ 0) (x : ℝ) :
    x * logb 2 (c * x) = x * logb 2 c + x * logb 2 x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rw [Real.logb_mul hc hx]; ring

/-- `x·log₂(x/c) = x·log₂x − x·log₂c` dla każdego `x` (przy `x = 0` obie strony to 0). -/
lemma mul_logb_div {c : ℝ} (hc : c ≠ 0) (x : ℝ) :
    x * logb 2 (x / c) = x * logb 2 x - x * logb 2 c := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rw [Real.logb_div hx hc]; ring

/-- **(c) Cena modelu z dodatku B = granica Halla–Branciarda** (najważniejsze twierdzenie
pliku). Dla `0 ≤ κ ≤ 1`: `I(κ) = 4 − H_ctx = 2 − h(Q) − P·log₂3`, przy `S = S(κ)` mamy
`Q = (4 − S)/8` i `P = (4 + S)/8`, więc `I(κ) = I_R(S(κ))` (wzór 29 u Halla i Branciarda,
Phys. Rev. A 102, 052228 (2020)). Przy κ = 1 („złe” λ mają wagę 0) działa konwencja
`0·log 0 = 0`. -/
theorem dodB_cena_eq_HB {κ : ℝ} (h0 : 0 ≤ κ) (h1 : κ ≤ 1) :
    cena κ = 4 - Hctx κ ∧
    4 - Hctx κ = 2 - Hbin (Qzle κ) - Pdobre κ * logb 2 3 ∧
    Qzle κ = (4 - Smodel κ) / 8 ∧ Pdobre κ = (4 + Smodel κ) / 8 ∧
    cena κ = IR (Smodel κ) := by
  have h2κ : (2 + κ) ≠ 0 := by positivity
  obtain ⟨-, -, hbrzeg, -, -, hPd, hQd⟩ := dodB_rozklad h0 h1
  -- p(x, y, λ)/(p(x, y)·p(λ)) = 16·p(λ | x, y), więc wyraz sumy to p + ¼·p·log₂p
  have hF : ∀ p : ℝ, (1 / 4 * p) * logb 2 ((1 / 4 * p) / (1 / 4 * (1 / 16))) =
      p + 1 / 4 * (p * logb 2 p) := by
    intro p
    rw [show (1 / 4 * p) / (1 / 4 * (1 / 16 : ℝ)) = 16 * p by ring, mul_assoc,
      mul_logb_mul (by norm_num : (16 : ℝ) ≠ 0), logb2_16]
    ring
  -- jeden kontekst: 12 dobrych λ o wadze a i 4 złe o wadze b
  have hctx : ∀ x y, ∑ k, (1 / 4 * pw κ x y k) *
      logb 2 ((1 / 4 * pw κ x y k) / (1 / 4 * (1 / 16))) = 1 - Hctx κ / 4 := by
    intro x y
    simp only [hF, pw_wzor h0]
    rw [suma_po_lambda (fun t => (1 + κ * t) / (8 * (2 + κ)) +
      1 / 4 * ((1 + κ * t) / (8 * (2 + κ)) * logb 2 ((1 + κ * t) / (8 * (2 + κ)))))]
    set a := (1 + κ) / (8 * (2 + κ)) with ha
    set b := (1 - κ) / (8 * (2 + κ)) with hb
    have hg1 : (1 + κ * ((1 : ℤ) : ℝ)) / (8 * (2 + κ)) = a := by push_cast; ring
    have hg2 : (1 + κ * ((-1 : ℤ) : ℝ)) / (8 * (2 + κ)) = b := by push_cast; ring
    have hPa : Pdobre κ / 12 = a := by rw [hPd]; ring
    have hQb : Qzle κ / 4 = b := by rw [hQd]; ring
    have hsum : 12 * a + 4 * b = 1 := by rw [ha, hb]; field_simp; ring
    rw [hg1, hg2, Hctx, hPa, hQb]
    linear_combination hsum
  have hcena : cena κ = 4 - Hctx κ := by
    unfold cena
    simp only [hbrzeg, hctx]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_bool, nsmul_eq_mul]
    ring
  -- log₂12 = 2 + log₂3, log₂4 = 2 i P + Q = 1
  have hH : 4 - Hctx κ = 2 - Hbin (Qzle κ) - Pdobre κ * logb 2 3 := by
    have e1 : 12 * (Pdobre κ / 12) * logb 2 (Pdobre κ / 12) =
        Pdobre κ * logb 2 (Pdobre κ) - Pdobre κ * (2 + logb 2 3) := by
      rw [show 12 * (Pdobre κ / 12) = Pdobre κ by ring, mul_logb_div (by norm_num), logb2_12]
    have e2 : 4 * (Qzle κ / 4) * logb 2 (Qzle κ / 4) =
        Qzle κ * logb 2 (Qzle κ) - Qzle κ * 2 := by
      rw [show 4 * (Qzle κ / 4) = Qzle κ by ring, mul_logb_div (by norm_num), logb2_4]
    have e3 : 1 - Qzle κ = Pdobre κ := by unfold Qzle; ring
    have e4 : Pdobre κ + Qzle κ = 1 := by unfold Qzle; ring
    unfold Hctx Hbin
    rw [e3]
    linear_combination e1 + e2 - 2 * e4
  have hQS : Qzle κ = (4 - Smodel κ) / 8 := by unfold Qzle Pdobre Smodel; field_simp; ring
  have hPS : Pdobre κ = (4 + Smodel κ) / 8 := by unfold Pdobre Smodel; field_simp; ring
  refine ⟨hcena, hH, hQS, hPS, ?_⟩
  unfold IR
  rw [← hQS, ← hPS]
  exact hcena.trans hH

/-- **κ = 0 nic nie kosztuje:** gdy waga historii nie zależy od ustawień (S = 2), wspólna
informacja λ i kontekstu wynosi 0. -/
theorem dodB_cena_kappa0 : cena 0 = 0 := by
  obtain ⟨h', h, -, -, -⟩ := dodB_cena_eq_HB (le_refl (0 : ℝ)) zero_le_one
  rw [h', h]
  have hP : Pdobre 0 = 3 / 4 := by norm_num [Pdobre]
  have hQ : Qzle 0 = 1 / 4 := by norm_num [Qzle, hP]
  have l1 : logb 2 (1 / 4) = -2 := by
    rw [Real.logb_div (by norm_num) (by norm_num), logb2_4]; simp
  have l2 : logb 2 (3 / 4) = logb 2 3 - 2 := by
    rw [Real.logb_div (by norm_num) (by norm_num), logb2_4]
  rw [hP, hQ, Hbin, show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num, l1, l2]
  ring

/-- **κ = 1 (S = 4):** cena `2 − log₂3 ≈ 0,415` bitu, czyli `I_R(4)` u Halla i Branciarda. -/
theorem dodB_cena_kappa1 : cena 1 = 2 - logb 2 3 := by
  obtain ⟨h', h, -, -, -⟩ := dodB_cena_eq_HB zero_le_one (le_refl (1 : ℝ))
  rw [h', h]
  have hP : Pdobre 1 = 1 := by norm_num [Pdobre]
  have hQ : Qzle 1 = 0 := by norm_num [Qzle, hP]
  rw [hP, hQ, Hbin]
  simp

/-- **Cena w punkcie S modelu z P4:** dla κ wymiernego z `[0, 1]` cena to `I_R(S)` przy
`S = P4.Sbell P4.unif κ` (wartość z `IV_14_20_petla`). -/
theorem dodB_cena_S (κ : ℚ) (h0 : 0 ≤ κ) (h1 : κ ≤ 1) :
    cena κ = IR (P4.Sbell P4.unif κ) := by
  have hS : ((P4.Sbell P4.unif κ : ℚ) : ℝ) = Smodel κ := by
    rw [P4.S_unif κ h0]; unfold Smodel; push_cast; ring
  rw [hS]
  exact (dodB_cena_eq_HB (by exact_mod_cast h0) (by exact_mod_cast h1)).2.2.2.2

/-- **D-B.38 jako wniosek.** Zdanie `P7.DB_38_info_petla` (przepisane dosłownie; `Petla/P7.lean`
nie jest importowany, żeby importy zostały wąskie) wynika z `dodB_cena_eq_HB` przy κ = 1.
Łańcuch: dodB_cena_eq_HB ⇒ DB_38_info_petla  [dokładnie] -/
theorem dodB_daje_DB_38 :
    let P : Bool → Bool → Fin 16 → ℝ := fun x y k =>
      (1 / 4) * ((P4.wg P4.unif 1 x y k : ℝ) / ∑ k', (P4.wg P4.unif 1 x y k' : ℝ))
    let Pk : Fin 16 → ℝ := fun k => ∑ x, ∑ y, P x y k
    (∑ x, ∑ y, ∑ k, P x y k * Real.logb 2 (P x y k / ((1 / 4) * Pk k))) = 2 - Real.logb 2 3 := by
  intro P Pk
  have hP : ∀ x y k, P x y k = 1 / 4 * pw 1 x y k := by
    intro x y k
    simp only [P]
    rw [dodB_model_P4 1 x y k]
    push_cast; ring_nf
  simp only [Pk, hP]
  exact dodB_cena_kappa1

/-- **Ten sam kształt co optymalny model Halla–Branciarda (ich tabela I).** Z reguły Bayesa
`p(x, y | λ) = p(x, y, λ)/p(λ)`: przy każdej λ para ustawień, w której `s·A·B = −1`, ma wagę
`p = (1 − κ)/(2(2 + κ))`, a każda z trzech pozostałych `(1 − p)/3`; przy tym `S = 4 − 8p`.
U Halla i Branciarda λ ma cztery wartości o dokładnie tej strukturze (wynik `−1` iloczynu
`s·A·B` w parze o wadze `p`); tu każda jest rozszczepiona na cztery kopie. -/
theorem dodB_jak_HB {κ : ℝ} (h0 : 0 ≤ κ) (h1 : κ ≤ 1) :
    (∀ x y k, (1 / 4 * pw κ x y k) / (∑ x' : Bool, ∑ y' : Bool, 1 / 4 * pw κ x' y' k) =
      if znak x y k = 1 then (1 - (1 - κ) / (2 * (2 + κ))) / 3 else (1 - κ) / (2 * (2 + κ))) ∧
    Smodel κ = 4 - 8 * ((1 - κ) / (2 * (2 + κ))) := by
  have h2κ : (2 + κ) ≠ 0 := by positivity
  obtain ⟨-, -, hbrzeg, -⟩ := dodB_rozklad h0 h1
  refine ⟨fun x y k => ?_, ?_⟩
  · rw [hbrzeg, pw_wzor h0]
    rcases znak_pm x y k with h | h <;> rw [h] <;> simp <;> field_simp <;> ring
  · unfold Smodel; field_simp; ring

end CenaModelu

/-! ## 2. Mapa znaku (Sheppard) -/

section Sheppard

/-- **Mapa znaku (Sheppard).** Dla `θ ∈ [0, π]`: `(2/π)·arcsin(cos θ) = 1 − 2θ/π`. Korelacja
kosinusowa przechodzi w znakach w trójkąt gotowego planu (rys. 14.3e). -/
theorem sheppard_cos_trojkat {θ : ℝ} (h0 : 0 ≤ θ) (hπ : θ ≤ π) :
    2 / π * arcsin (cos θ) = 1 - 2 * θ / π := by
  rw [← sin_pi_div_two_sub, arcsin_sin (by linarith) (by linarith)]
  field_simp

/-- **Cirelson do planu:** `(2/π)·arcsin(1/√2) = ½`, więc w odczycie znaków kwantowe `2√2`
(cztery ogniwa po `1/√2`) daje dokładnie `4·½ = 2`, granicę gotowego planu. -/
theorem sheppard_cirelson_do_planu :
    2 / π * arcsin (1 / √2) = 1 / 2 ∧ 4 * (2 / π * arcsin (1 / √2)) = 2 := by
  have h : (1 : ℝ) / √2 = cos (π / 4) := by
    rw [cos_pi_div_four]
    field_simp
    rw [Real.sq_sqrt (by norm_num)]
  have hπ := pi_pos
  have h2 : 2 / π * arcsin (1 / √2) = 1 / 2 := by
    rw [h, sheppard_cos_trojkat (by positivity) (by linarith)]
    field_simp
    ring
  exact ⟨h2, by rw [h2]; norm_num⟩

end Sheppard

/-! ## 3. Jedna pętla, trzy odczyty; lustro ⅛ obrotu -/

section TrzyOdczyty

/-- Odczyt progowy (widok globalny, każda para przycisków ma własną tarczę): pełna zgoda `+1`,
gdy niezgodność `θ` jest mniejsza niż ¼ obrotu (`cos θ > 0`), inaczej pełna niezgoda `−1`. -/
noncomputable def progowy (θ : ℝ) : ℝ := if 0 < cos θ then 1 else -1

/-- Odczyt wspólnego ukrytego kierunku z ostrym progiem: trójkąt `1 − 2|θ|/π` (niezgodność
`θ ∈ [−π, π]`). Odczyt przez rzut na oś (jedna tarcza) to po prostu `cos θ`. -/
noncomputable def trojkat (θ : ℝ) : ℝ := 1 - 2 * |θ| / π

/-- Pętla Ani i Bartka czytana odczytem `f`:
`S = f(a₀ − b₀) + f(a₀ − b₁) + f(a₁ − b₀) − f(a₁ − b₁)`. -/
noncomputable def petlaS (f : ℝ → ℝ) (a₀ a₁ b₀ b₁ : ℝ) : ℝ :=
  f (a₀ - b₀) + f (a₀ - b₁) + f (a₁ - b₀) - f (a₁ - b₁)

/-- **Trzy odczyty przy ⅛ obrotu** (rys. 14.3b): odczyt progowy daje 1, kosinus `√2/2`,
trójkąt `1 − 2θ/π = ½`; cztery ogniwa dają więc `4`, `2√2` i `2`. -/
theorem trzy_odczyty :
    progowy (π / 4) = 1 ∧ cos (π / 4) = √2 / 2 ∧
    trojkat (π / 4) = 1 - 2 * (π / 4) / π ∧ 1 - 2 * (π / 4) / π = 1 / 2 ∧
    4 * progowy (π / 4) = 4 ∧ 4 * cos (π / 4) = 2 * √2 ∧ 4 * trojkat (π / 4) = 2 := by
  have hπ := pi_pos
  have hp : progowy (π / 4) = 1 := by simp [progowy]
  have ht0 : trojkat (π / 4) = 1 - 2 * (π / 4) / π := by
    rw [trojkat, abs_of_pos (by positivity)]
  have ht1 : 1 - 2 * (π / 4) / π = 1 / 2 := by field_simp; ring
  refine ⟨hp, cos_pi_div_four, ht0, ht1, by rw [hp]; norm_num,
    by rw [cos_pi_div_four]; ring, by rw [ht0, ht1]; norm_num⟩

/-- **Jedna pętla, trzy odczyty** (rozdz. 14): ta sama pętla Ani (0 i ¼ obrotu) i Bartka
(⅛ i ⅞ obrotu; ⅞ ≡ −⅛ modulo pełny obrót), trzy odczyty niezgodności: próg daje 4, rzut na
oś `2√2`, ostry próg wspólnego kierunku 2. -/
theorem trzy_odczyty_petla :
    petlaS progowy 0 (π / 2) (π / 4) (-(π / 4)) = 4 ∧
    petlaS cos 0 (π / 2) (π / 4) (-(π / 4)) = 2 * √2 ∧
    petlaS trojkat 0 (π / 2) (π / 4) (-(π / 4)) = 2 := by
  have hπ := pi_pos
  have e1 : (0 : ℝ) - π / 4 = -(π / 4) := by ring
  have e2 : (0 : ℝ) - -(π / 4) = π / 4 := by ring
  have e3 : π / 2 - π / 4 = π / 4 := by ring
  have e4 : π / 2 - -(π / 4) = π - π / 4 := by ring
  have c4 : cos (π - π / 4) = -(√2 / 2) := by rw [cos_pi_sub, cos_pi_div_four]
  have hr : 0 < √2 / 2 := by positivity
  refine ⟨?_, ?_, ?_⟩
  · have hn : ¬ (0 < -(√2 / 2)) := by linarith
    simp only [petlaS, progowy, e1, e2, e3, e4, cos_neg, cos_pi_div_four, c4, hr, hn,
      ↓reduceIte]
    norm_num
  · simp only [petlaS, e1, e2, e3, e4, cos_neg, cos_pi_div_four, c4]
    ring
  · simp only [petlaS, trojkat, e1, e2, e3, e4, abs_neg]
    rw [abs_of_pos (by positivity : (0 : ℝ) < π / 4),
      abs_of_pos (by linarith : (0 : ℝ) < π - π / 4)]
    field_simp
    ring

/-- Trzeci odczyt to mapa znaku drugiego: `trojkat θ = (2/π)·arcsin(cos θ)` na `[−π, π]`. -/
theorem trojkat_eq_sheppard {θ : ℝ} (h0 : -π ≤ θ) (hπ : θ ≤ π) :
    trojkat θ = 2 / π * arcsin (cos θ) := by
  rw [← cos_abs θ, sheppard_cos_trojkat (abs_nonneg θ) (abs_le.mpr ⟨h0, hπ⟩), trojkat]

/-- **Punkt stały lustra ⅛ obrotu:** na `[0, π/2]` część widoczna `cos θ` równa się ukrytej
`sin θ` tylko przy `θ = π/4`. -/
theorem lustro_punkt_staly {θ : ℝ} (h0 : 0 ≤ θ) (h2 : θ ≤ π / 2) :
    cos θ = sin θ ↔ θ = π / 4 := by
  have hπ := pi_pos
  constructor
  · intro h
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : sin θ < sin (π / 4) :=
        sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) (by linarith) hlt
      have h3 : cos (π / 4) < cos θ := cos_lt_cos_of_nonneg_of_le_pi h0 (by linarith) hlt
      rw [sin_pi_div_four] at h1
      rw [cos_pi_div_four] at h3
      linarith
    · have h1 : sin (π / 4) < sin θ := sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) h2 hgt
      have h3 : cos θ < cos (π / 4) :=
        cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by linarith) hgt
      rw [sin_pi_div_four] at h1
      rw [cos_pi_div_four] at h3
      linarith
  · rintro rfl
    rw [cos_pi_div_four, sin_pi_div_four]

/-- **Lustro przenosi S w √(16 − S²):** `(4 cos θ)² + (4 sin θ)² = 16`, a na `[0, π/2]`
lustro `θ ↦ π/2 − θ` przenosi `S = 4 cos θ ≥ 0` w `√(16 − S²)`. -/
theorem lustro_S (θ : ℝ) :
    (4 * cos θ) ^ 2 + (4 * sin θ) ^ 2 = 16 ∧
    (0 ≤ θ → θ ≤ π / 2 → 0 ≤ 4 * cos θ ∧ 4 * cos (π / 2 - θ) = √(16 - (4 * cos θ) ^ 2)) := by
  have hπ := pi_pos
  have hsc := sin_sq_add_cos_sq θ
  refine ⟨by linear_combination 16 * hsc, fun h0 h2 => ⟨?_, ?_⟩⟩
  · have := cos_nonneg_of_mem_Icc ⟨by linarith, h2⟩
    linarith
  · rw [cos_pi_div_two_sub]
    have hs : 0 ≤ sin θ := sin_nonneg_of_nonneg_of_le_pi h0 (by linarith)
    rw [show 16 - (4 * cos θ) ^ 2 = (4 * sin θ) ^ 2 by linear_combination (-16) * hsc,
      Real.sqrt_sq (by linarith)]

/-- **Jedyny punkt stały lustra S ↦ √(16 − S²)** wśród `S ≥ 0` to `S = 2√2` (punkt Cirelsona,
rys. 14.3d). -/
theorem lustro_S_punkt_staly {S : ℝ} (hS : 0 ≤ S) : S = √(16 - S ^ 2) ↔ S = 2 * √2 := by
  have h8 : (2 * √2) ^ 2 = 8 := by rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
  constructor
  · intro h
    have hq : S ^ 2 = 16 - S ^ 2 := by
      rcases le_or_gt 0 (16 - S ^ 2) with hpos | hneg
      · calc S ^ 2 = (√(16 - S ^ 2)) ^ 2 := by rw [← h]
          _ = 16 - S ^ 2 := Real.sq_sqrt hpos
      · rw [Real.sqrt_eq_zero'.mpr hneg.le] at h
        rw [h] at hneg
        norm_num at hneg
    have hS8 : S ^ 2 = (2 * √2) ^ 2 := by rw [h8]; linarith
    exact (pow_left_inj₀ hS (by positivity) two_ne_zero).mp hS8
  · rintro rfl
    rw [h8, show (16 : ℝ) - 8 = (2 * √2) ^ 2 by rw [h8]; norm_num, Real.sqrt_sq (by positivity)]

end TrzyOdczyty

/-! ## 4. Filtr = aberracja -/

section Filtr

/-- **Filtr = aberracja** (czysta algebra, dla dowolnych `t, k ∈ ℝ`). Z `c = (1 − t²)/(1 + t²)`
i `β = (1 − k²)/(1 + k²)`: `(1 − k²t²)/(1 + k²t²) = (c + β)/(1 + β·c)`. Przy `t = tg χ`
i `t′ = k·t = tg χ′` to `cos 2χ′ = (cos 2χ + β)/(1 + β·cos 2χ)`: wzór aberracji. -/
theorem filtr_aberracja (t k : ℝ) :
    (1 - k ^ 2 * t ^ 2) / (1 + k ^ 2 * t ^ 2) =
      ((1 - t ^ 2) / (1 + t ^ 2) + (1 - k ^ 2) / (1 + k ^ 2)) /
        (1 + (1 - k ^ 2) / (1 + k ^ 2) * ((1 - t ^ 2) / (1 + t ^ 2))) := by
  have ht : 0 < 1 + t ^ 2 := by positivity
  have hk : 0 < 1 + k ^ 2 := by positivity
  have hkt : 0 < 1 + k ^ 2 * t ^ 2 := by positivity
  have hc : (1 - t ^ 2) / (1 + t ^ 2) + (1 - k ^ 2) / (1 + k ^ 2) =
      2 * (1 - k ^ 2 * t ^ 2) / ((1 + t ^ 2) * (1 + k ^ 2)) := by
    field_simp; ring
  have hd : 1 + (1 - k ^ 2) / (1 + k ^ 2) * ((1 - t ^ 2) / (1 + t ^ 2)) =
      2 * (1 + k ^ 2 * t ^ 2) / ((1 + t ^ 2) * (1 + k ^ 2)) := by
    field_simp; ring
  rw [hc, hd, div_div_div_cancel_right₀ (by positivity)]
  field_simp

/-- `cos 2x = (1 − tg²x)/(1 + tg²x)` przy `cos x ≠ 0`. -/
lemma cos_dwa_tg {x : ℝ} (hx : cos x ≠ 0) :
    cos (2 * x) = (1 - tan x ^ 2) / (1 + tan x ^ 2) := by
  rw [tan_eq_sin_div_cos, cos_two_mul]
  field_simp
  linear_combination (2 * cos x ^ 2) * sin_sq_add_cos_sq x

/-- **Filtr = aberracja, wersja z kątami:** jeśli `tg χ′ = k·tg χ` (filtr przepuszcza drugą
fazę k razy słabiej), to `cos 2χ′ = (cos 2χ + β)/(1 + β·cos 2χ)`, `β = (1 − k²)/(1 + k²)`. -/
theorem filtr_aberracja_kat {χ χ' k : ℝ} (hc : cos χ ≠ 0) (hc' : cos χ' ≠ 0)
    (h : tan χ' = k * tan χ) :
    cos (2 * χ') = (cos (2 * χ) + (1 - k ^ 2) / (1 + k ^ 2)) /
      (1 + (1 - k ^ 2) / (1 + k ^ 2) * cos (2 * χ)) := by
  rw [cos_dwa_tg hc', cos_dwa_tg hc, h, mul_pow]
  exact filtr_aberracja (tan χ) k

/-- **Stosunek promieni to e do potęgi szybkości:** przy `tg χ = R₂/R₁` liczba `cos 2χ`
równa się `tanh ζ`, `ζ = ln(R₁/R₂)`. -/
theorem kat_mieszania_szybkosc {R₁ R₂ : ℝ} (h₁ : 0 < R₁) (h₂ : 0 < R₂) :
    (1 - (R₂ / R₁) ^ 2) / (1 + (R₂ / R₁) ^ 2) = tanh (log (R₁ / R₂)) := by
  rw [tanh_eq_sinh_div_cosh, sinh_eq, cosh_eq, exp_neg, exp_log (by positivity)]
  field_simp

/-- **Gra Bella dla pary o kącie mieszania χ:** `2√(1 + sin²2χ) = 2√(2 − cos²2χ)`, czyli
`2√(2 − v²)` przy „prędkości” `v = cos 2χ`. -/
theorem bell_pary_v (χ : ℝ) : 2 * √(1 + sin (2 * χ) ^ 2) = 2 * √(2 - cos (2 * χ) ^ 2) := by
  rw [show 1 + sin (2 * χ) ^ 2 = 2 - cos (2 * χ) ^ 2 by linarith [sin_sq_add_cos_sq (2 * χ)]]

/-- **Liczby z ramki „Jedna sfera”:** stosunek promieni 3 : 1 to „prędkość” `tanh(ln 3) = 4/5`,
ten sam ułamek co `½ ⊕ ½` w łańcuchu ram, i gra Bella `2√(2 − (4/5)²) = 2√34/5`; para o kącie
mieszania 1/16 obrotu daje `2√(3/2)`; filtr `k = 1 + √2` to „prędkość” `β = −1/√2`, która
przenosi `cos 2χ = 1/√2` w 0, a wtedy gra Bella daje `2√2`. -/
theorem ramka_liczby :
    tanh (log 3) = 4 / 5 ∧ (1 / 2 + 1 / 2) / (1 + 1 / 2 * (1 / 2)) = (4 / 5 : ℝ) ∧
    2 * √(2 - (4 / 5 : ℝ) ^ 2) = 2 / 5 * √34 ∧
    2 * √(1 + sin (2 * (π / 8)) ^ 2) = 2 * √(3 / 2) ∧
    (1 - (1 + √2) ^ 2) / (1 + (1 + √2) ^ 2) = -(√2 / 2) ∧
    (√2 / 2 + -(√2 / 2)) / (1 + -(√2 / 2) * (√2 / 2)) = 0 ∧
    2 * √(2 - (0 : ℝ) ^ 2) = 2 * √2 := by
  have hs : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  refine ⟨?_, by norm_num, ?_, ?_, ?_, by ring, by norm_num⟩
  · have h := kat_mieszania_szybkosc (by norm_num : (0 : ℝ) < 3) (by norm_num : (0 : ℝ) < 1)
    rw [div_one] at h
    rw [← h]
    norm_num
  · rw [show (2 : ℝ) - (4 / 5) ^ 2 = 34 / 25 by norm_num,
      Real.sqrt_div' 34 (by norm_num : (0 : ℝ) ≤ 25),
      show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    ring
  · rw [show 2 * (π / 8) = π / 4 by ring, sin_pi_div_four, div_pow, hs]
    norm_num
  · rw [div_eq_iff (by positivity)]
    linear_combination (√2 / 2) * hs

end Filtr

/-! ## 5. Kratka dualna w 2D to ta sama kratka obrócona o ćwierć obrotu -/

section KratkaDualna

/-- Ćwierć obrotu: `J = !![0, −1; 1, 0]`. -/
def J : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; 1, 0]

/-- `J` to ćwierć obrotu: ortogonalna, o wyznaczniku 1, a dwa razy złożona daje `−1`
(jak `i·i = −1`). -/
theorem J_cwierc_obrotu : Jᵀ * J = 1 ∧ J.det = 1 ∧ J * J = -1 := by
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [J, Matrix.mul_apply, Fin.sum_univ_two]
  · simp [J, Matrix.det_fin_two_of]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [J, Matrix.mul_apply, Fin.sum_univ_two]

/-- **Kratka dualna to kratka obrócona o ćwierć obrotu** (epilog, widok piąty). Baza dualna
`(B⁻¹)ᵀ` to `(det B)⁻¹·(J·B·Jᵀ)`; nowa baza jest dualna do `B`: jej parowanie z `B` daje `1`. -/
theorem dualna_obrocona (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0) :
    (B⁻¹)ᵀ = (B.det)⁻¹ • (J * B * Jᵀ) ∧ ((B.det)⁻¹ • (J * B * Jᵀ))ᵀ * B = 1 := by
  have h : (B⁻¹)ᵀ = (B.det)⁻¹ • (J * B * Jᵀ) := by
    rw [Matrix.inv_def, Matrix.transpose_smul, Ring.inverse_eq_inv']
    congr 1
    rw [Matrix.adjugate_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [J, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct]
  refine ⟨h, ?_⟩
  rw [← h, Matrix.transpose_transpose]
  exact Matrix.nonsing_inv_mul B (isUnit_iff_ne_zero.mpr hB)

end KratkaDualna

/-! ## 6. Zamiana faz w S³ to obrót -/

section ZamianaFaz

/-- Zamiana faz `(x₁, x₂, x₃, x₄) ↦ (x₃, x₄, x₁, x₂)`, czyli `(z₁, z₂) ↦ (z₂, z₁)` przy
`z₁ = x₁ + i·x₂`, `z₂ = x₃ + i·x₄`. -/
def Pz : Matrix (Fin 4) (Fin 4) ℝ := !![0, 0, 1, 0; 0, 0, 0, 1; 1, 0, 0, 0; 0, 1, 0, 0]

/-- Torus w S³: `|z₁|² = c²`, `|z₂|² = s²`. -/
def torus (c s : ℝ) (x : Fin 4 → ℝ) : Prop :=
  x 0 ^ 2 + x 1 ^ 2 = c ^ 2 ∧ x 2 ^ 2 + x 3 ^ 2 = s ^ 2

lemma Pz_mulVec (x : Fin 4 → ℝ) : Pz *ᵥ x = ![x 2, x 3, x 0, x 1] := by
  ext i
  fin_cases i <;> simp [Pz, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

/-- **Zamiana faz to obrót:** `Pᵀ·P = 1`, `det P = 1`, a torus `(c², s²)` przechodzi w torus
`(s², c²)`. -/
theorem zamiana_faz_obrot :
    Pzᵀ * Pz = 1 ∧ Pz.det = 1 ∧
    ∀ (c s : ℝ) (x : Fin 4 → ℝ), torus c s x → torus s c (Pz *ᵥ x) := by
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Pz, Matrix.mul_apply, Fin.sum_univ_four]
  · simp [Pz, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  · rintro c s x ⟨h1, h2⟩
    rw [Pz_mulVec]
    exact ⟨by simpa using h2, by simpa using h1⟩

/-- **Lustro stoi przy równych promieniach:** dla `c, s ≥ 0` zamiana faz zostawia torus
`(c², s²)` w miejscu dokładnie wtedy, gdy `c = s` (torus Clifforda). -/
theorem zamiana_faz_punkt_staly {c s : ℝ} (hc : 0 ≤ c) (hs : 0 ≤ s) :
    (∀ x : Fin 4 → ℝ, torus c s x → torus c s (Pz *ᵥ x)) ↔ c = s := by
  constructor
  · intro h
    have h1 := h ![c, 0, s, 0] ⟨by simp, by simp⟩
    rw [Pz_mulVec] at h1
    have h2 : s ^ 2 = c ^ 2 := by simpa using h1.1
    exact ((pow_left_inj₀ hs hc two_ne_zero).mp h2).symm
  · rintro rfl x ⟨h1, h2⟩
    rw [Pz_mulVec]
    exact ⟨by simpa using h2, by simpa using h1⟩

end ZamianaFaz

/-! ## 7. Lorentz z SL(2, ℂ) -/

section Lorentz

/-- Macierz hermitowska czterowektora `(x₀, x₁, x₂, x₃)`:
`X = (x₀ + x₃, x₁ − i·x₂; x₁ + i·x₂, x₀ − x₃)`. -/
noncomputable def Xh (x₀ x₁ x₂ x₃ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(x₀ + x₃ : ℂ), x₁ - x₂ * Complex.I; x₁ + x₂ * Complex.I, x₀ - x₃]

/-- **SL(2, ℂ) zachowuje wyznacznik:** przy `det A = 1` i dowolnej `X`:
`det(A·X·Aᴴ) = det X`. -/
theorem det_lorentz (A X : Matrix (Fin 2) (Fin 2) ℂ) (hA : A.det = 1) :
    (A * X * Aᴴ).det = X.det := by
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose, hA, star_one, one_mul, mul_one]

/-- **Wyznacznik to forma Minkowskiego:** `X` jest hermitowska i
`det X = x₀² − x₁² − x₂² − x₃²`. -/
theorem det_minkowski (x₀ x₁ x₂ x₃ : ℝ) :
    (Xh x₀ x₁ x₂ x₃).IsHermitian ∧
    (Xh x₀ x₁ x₂ x₃).det = ((x₀ ^ 2 - x₁ ^ 2 - x₂ ^ 2 - x₃ ^ 2 : ℝ) : ℂ) := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Xh, Matrix.conjTranspose_apply, Complex.ext_iff]
  · rw [Xh, Matrix.det_fin_two_of]
    push_cast
    linear_combination ((x₂ : ℂ) ^ 2) * Complex.I_sq

/-- Każda hermitowska macierz 2×2 to `X` pewnego czterowektora. -/
lemma hermitowska_Xh (M : Matrix (Fin 2) (Fin 2) ℂ) (hM : M.IsHermitian) :
    ∃ x₀ x₁ x₂ x₃ : ℝ, M = Xh x₀ x₁ x₂ x₃ := by
  refine ⟨((M 0 0).re + (M 1 1).re) / 2, (M 1 0).re, (M 1 0).im,
    ((M 0 0).re - (M 1 1).re) / 2, ?_⟩
  have h00 := hM.apply 0 0
  have h11 := hM.apply 1 1
  have h01 := hM.apply 0 1
  rw [Complex.ext_iff] at h00 h11 h01
  simp only [Complex.star_def, Complex.conj_re, Complex.conj_im] at h00 h11 h01
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [Xh] <;> linarith

/-- **Lorentz z SL(2, ℂ):** `A` z `det A = 1` przenosi czterowektor `x` w czterowektor `y`
(`A·X(x)·Aᴴ = X(y)`) o tej samej formie Minkowskiego. -/
theorem lorentz_SL2C (A : Matrix (Fin 2) (Fin 2) ℂ) (hA : A.det = 1) (x₀ x₁ x₂ x₃ : ℝ) :
    ∃ y₀ y₁ y₂ y₃ : ℝ, A * Xh x₀ x₁ x₂ x₃ * Aᴴ = Xh y₀ y₁ y₂ y₃ ∧
      y₀ ^ 2 - y₁ ^ 2 - y₂ ^ 2 - y₃ ^ 2 = x₀ ^ 2 - x₁ ^ 2 - x₂ ^ 2 - x₃ ^ 2 := by
  obtain ⟨y₀, y₁, y₂, y₃, hy⟩ := hermitowska_Xh _
    (Matrix.isHermitian_mul_mul_conjTranspose A (det_minkowski x₀ x₁ x₂ x₃).1)
  refine ⟨y₀, y₁, y₂, y₃, hy, ?_⟩
  have h := det_lorentz A (Xh x₀ x₁ x₂ x₃) hA
  rw [hy, (det_minkowski y₀ y₁ y₂ y₃).2, (det_minkowski x₀ x₁ x₂ x₃).2] at h
  exact_mod_cast h

end Lorentz

end LekcjaModulo.JednoLustro

#print axioms LekcjaModulo.JednoLustro.dodB_dobre_12
#print axioms LekcjaModulo.JednoLustro.dodB_kazda_lambda_3
#print axioms LekcjaModulo.JednoLustro.dodB_model_P4
#print axioms LekcjaModulo.JednoLustro.dodB_rozklad
#print axioms LekcjaModulo.JednoLustro.dodB_cena_eq_HB
#print axioms LekcjaModulo.JednoLustro.dodB_cena_kappa0
#print axioms LekcjaModulo.JednoLustro.dodB_cena_kappa1
#print axioms LekcjaModulo.JednoLustro.dodB_cena_S
#print axioms LekcjaModulo.JednoLustro.dodB_daje_DB_38
#print axioms LekcjaModulo.JednoLustro.dodB_jak_HB
#print axioms LekcjaModulo.JednoLustro.sheppard_cos_trojkat
#print axioms LekcjaModulo.JednoLustro.sheppard_cirelson_do_planu
#print axioms LekcjaModulo.JednoLustro.trzy_odczyty
#print axioms LekcjaModulo.JednoLustro.trzy_odczyty_petla
#print axioms LekcjaModulo.JednoLustro.trojkat_eq_sheppard
#print axioms LekcjaModulo.JednoLustro.lustro_punkt_staly
#print axioms LekcjaModulo.JednoLustro.lustro_S
#print axioms LekcjaModulo.JednoLustro.lustro_S_punkt_staly
#print axioms LekcjaModulo.JednoLustro.filtr_aberracja
#print axioms LekcjaModulo.JednoLustro.filtr_aberracja_kat
#print axioms LekcjaModulo.JednoLustro.kat_mieszania_szybkosc
#print axioms LekcjaModulo.JednoLustro.bell_pary_v
#print axioms LekcjaModulo.JednoLustro.ramka_liczby
#print axioms LekcjaModulo.JednoLustro.J_cwierc_obrotu
#print axioms LekcjaModulo.JednoLustro.dualna_obrocona
#print axioms LekcjaModulo.JednoLustro.zamiana_faz_obrot
#print axioms LekcjaModulo.JednoLustro.zamiana_faz_punkt_staly
#print axioms LekcjaModulo.JednoLustro.det_lorentz
#print axioms LekcjaModulo.JednoLustro.det_minkowski
#print axioms LekcjaModulo.JednoLustro.lorentz_SL2C
