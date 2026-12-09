import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Sprężyna holonomiczna 3D, tarcza pączkowania (1/5), próg pamięci K ≥ 13 i kanał odpływu
(rozdz. 15a, 17, 18, 22, 23, 24 i dodatek F „Lekcji modulo”, uzupełnienie z 07.12.2026)

Siedem bloków formalizujących odkrycia z silnika toroidalno-fraktalnego GPU (`torus-brain-v2`):

1. **Tarcza pączkowania holonomii i ułamek 1/5** (rozdz. 22, obraz między krokiem 3 a 4 ramki):
   `kardioida_nadwyzka_sin_kw` oraz `kardioida_holonomii_jedna_piata`.
2. **Próg neurogenezy K ≥ 13 dla bohatera 3 : 1** (rozdz. 1, 17 i 23):
   `prog_trwalosci_bohatera_3_1_K13`.
3. **Zegar i pamięć w ortogonalnych włóknach** (rozdz. 17, przypis `[^zegar]`):
   `podprzestrzen_zegara_i_pamieci_ortogonalna`.
4. **Szew rozdz. 3 ↔ rozdz. 23: holonomia łamie jednorodne mnożenie stopni sprężyny**:
   `sprezyna_z_holonomia_lamie_jednorodnosc`.
5. **Emergentna bariera kontaktowa ciał-torusów i skurcz 3-piętrowego zoomu po pączkach**:
   `bariera_kontaktowa_i_skurcz_fraktalny`.
6. **Dyskretny krok środkowy (Cayley / Implicit Midpoint) na sferze fazowej**:
   `krok_srodkowy_cayleya_norma` oraz `krok_srodkowy_cayleya_odwracalnosc`.
7. **Podwójny obieg spinora S³ → S² oraz I i II zasada kanału odpływu**:
   `podwojny_obieg_spinora_hopf` oraz `bilans_odplywu_pierwsza_i_druga_zasada`.
-/

namespace LekcjaModulo.TorusFraktalHolonomia

open Real

/-! ## 1. Tarcza pączkowania holonomii i dokładny ułamek 1/5 (rozdz. 22) -/

/-- Część rzeczywista punktu brzegu głównej kardioidy `z ↦ z² + c` dla ułamka obrotu `ϑ`. -/
noncomputable def kardioidaRe (vartheta : ℝ) : ℝ :=
  (1 / 2 : ℝ) * cos (2 * π * vartheta) - (1 / 4 : ℝ) * cos (4 * π * vartheta)

/-- Część urojona punktu brzegu głównej kardioidy `z ↦ z² + c` dla ułamka obrotu `ϑ`. -/
noncomputable def kardioidaIm (vartheta : ℝ) : ℝ :=
  (1 / 2 : ℝ) * sin (2 * π * vartheta) - (1 / 4 : ℝ) * sin (4 * π * vartheta)

/-- Kwadrat odległości punktu kardioidy `c(ϑ)` od zera. -/
noncomputable def kardioidaNormKw (vartheta : ℝ) : ℝ :=
  (kardioidaRe vartheta) ^ 2 + (kardioidaIm vartheta) ^ 2

/-- **Odkrycie A1** ✅ (rozdz. 22). Dla każdego ułamka obrotu `ϑ ∈ ℝ` nadwyżka kwadratu progu
pączkowania `|c(ϑ)|²` ponad ostrze bez holonomii `|c(0)|² = 1/16` wynosi dokładnie
`(1 − cos(2πϑ)) / 4 = ½ · sin²(πϑ)`. -/
theorem kardioida_nadwyzka_sin_kw (vartheta : ℝ) :
    kardioidaNormKw 0 = 1 / 16 ∧
    kardioidaNormKw vartheta - kardioidaNormKw 0 =
      (1 / 2 : ℝ) * (sin (π * vartheta)) ^ 2 := by
  have h0 : kardioidaNormKw 0 = 1 / 16 := by
    unfold kardioidaNormKw kardioidaRe kardioidaIm
    simp [cos_zero, sin_zero]
    norm_num
  refine ⟨h0, ?_⟩
  rw [h0]
  unfold kardioidaNormKw kardioidaRe kardioidaIm
  have h4c : 4 * π * vartheta = 2 * (2 * π * vartheta) := by ring
  have h2c : 2 * π * vartheta = 2 * (π * vartheta) := by ring
  rw [h4c, cos_two_mul, sin_two_mul]
  have sc1 : cos (2 * π * vartheta) ^ 2 + sin (2 * π * vartheta) ^ 2 = 1 :=
    cos_sq_add_sin_sq (2 * π * vartheta)
  have hdiff :
      ((1 / 2 : ℝ) * cos (2 * π * vartheta) -
        (1 / 4 : ℝ) * (2 * cos (2 * π * vartheta) ^ 2 - 1)) ^ 2 +
      ((1 / 2 : ℝ) * sin (2 * π * vartheta) -
        (1 / 4 : ℝ) * (2 * sin (2 * π * vartheta) * cos (2 * π * vartheta))) ^ 2 -
        1 / 16 =
      (1 - cos (2 * π * vartheta)) / 4 := by
    have hs2 : sin (2 * π * vartheta) ^ 2 = 1 - cos (2 * π * vartheta) ^ 2 := by
      linarith [sc1]
    nlinarith [hs2, sq_nonneg (cos (2 * π * vartheta) ^ 2)]
  rw [hdiff, h2c, cos_two_mul]
  have sc2 : cos (π * vartheta) ^ 2 + sin (π * vartheta) ^ 2 = 1 :=
    cos_sq_add_sin_sq (π * vartheta)
  linarith

/-- **Odkrycie A2** ✅ (rozdz. 22, między krokiem 3 a 4 ramki). Dla holonomii długiego obiegu
`ϑ_s = ⅙` oraz krótkiego obiegu `ϑ_t = ½` nadwyżki progów pączkowania ponad ostrze wynoszą
odpowiednio `Δ_s = ⅛` i `Δ_t = ½`, a udział pierwszej w sumie obu wynosi dokładnie **1/5**. -/
theorem kardioida_holonomii_jedna_piata :
    let delta_s := kardioidaNormKw (1 / 6 : ℝ) - kardioidaNormKw 0
    let delta_t := kardioidaNormKw (1 / 2 : ℝ) - kardioidaNormKw 0
    delta_s = 1 / 8 ∧ delta_t = 1 / 2 ∧ delta_s / (delta_s + delta_t) = 1 / 5 := by
  dsimp only
  rw [(kardioida_nadwyzka_sin_kw (1 / 6 : ℝ)).2,
      (kardioida_nadwyzka_sin_kw (1 / 2 : ℝ)).2]
  have h6 : π * (1 / 6 : ℝ) = π / 6 := by ring
  have h2 : π * (1 / 2 : ℝ) = π / 2 := by ring
  rw [h6, h2, sin_pi_div_six, sin_pi_div_two]
  norm_num

/-! ## 2. Próg neurogenezy K ≥ 13 dla bohatera 3 : 1 (rozdz. 1, 17 i 23) -/

/-- Kryterium trwałości nawinięcia `w` na dyskretnym pierścieniu `K` połączeń: `w / K < ¼`. -/
def trwaleNawiniecie (w K : ℕ) : Prop := 0 < w ∧ 4 * w < K

/-- **Odkrycie B** ✅ (rozdz. 1, 17, 23). Pierścień `K = 4` nie utrzymuje żadnego dodatniego zwoju;
`K = 10` utrzymuje `w = 2`, ale nie `w = 3`; kratka `K = 12 = 6 · 2` leży dokładnie na progu
chwiejności `4 · 3 = 12`, a nawinięcie bohatera `3 : 1` (`w = 3`) staje się trwałym dołkiem
dokładnie dla `K ≥ 13`. -/
theorem prog_trwalosci_bohatera_3_1_K13 :
    (∀ w : ℕ, ¬ trwaleNawiniecie w 4) ∧
    (trwaleNawiniecie 2 10 ∧ ¬ trwaleNawiniecie 3 10) ∧
    (6 * 2 = 12 ∧ 4 * 3 = 12 ∧ ¬ trwaleNawiniecie 3 12) ∧
    (∀ K : ℕ, trwaleNawiniecie 3 K ↔ 13 ≤ K) := by
  unfold trwaleNawiniecie
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro w hw; omega
  · omega
  · omega
  · intro K; omega

/-! ## 3. Zegar i pamięć w ortogonalnych włóknach (rozdz. 17, przypis `[^zegar]`) -/

/-- **Odkrycie C** ✅ (rozdz. 17). Jeśli stan pod-torusa rozkłada się ortogonalnie na składową
nośną zegara/pamięci `(c₁, c₂)` oraz prostopadłą składową lokalną `(d₁, d₂)` (`c₁·d₁ + c₂·d₂ = 0`),
to suma kwadratów amplitud rozkłada się bez wyrazów mieszanych, a rzut na włókno zegara nośnego
pozostaje nienaruszony. -/
theorem podprzestrzen_zegara_i_pamieci_ortogonalna
    (c1 c2 d1 d2 : ℝ) (hort : c1 * d1 + c2 * d2 = 0) :
    (c1 + d1) ^ 2 + (c2 + d2) ^ 2 = (c1 ^ 2 + c2 ^ 2) + (d1 ^ 2 + d2 ^ 2) ∧
    ((c1 + d1) * c1 + (c2 + d2) * c2 = c1 ^ 2 + c2 ^ 2) := by
  constructor <;> nlinarith [hort]

/-! ## 4. Szew rozdz. 3 ↔ rozdz. 23: holonomia łamie jednorodne mnożenie stopni -/

/-- Krok kwadratowy z przesunięciem holonomicznym `c`. -/
def krokPaczka (c z : ℂ) : ℂ := z ^ 2 + c

/-- **Odkrycie D** ✅ (rozdz. 3 i 23). Bez holonomii (`c = 0`) dwukrotne złożenie `z ↦ z² + c`
jest czystym mnożeniem stopni `z ↦ z⁴`. Dla każdego niezerowego `c ∈ ℂ` złożenie `f_c ∘ f_c`
przestaje być równoznaczne z `z ↦ z⁴`. -/
theorem sprezyna_z_holonomia_lamie_jednorodnosc :
    (∀ z : ℂ, krokPaczka 0 (krokPaczka 0 z) = z ^ 4) ∧
    (∀ c : ℂ, c ≠ 0 → ¬ (∀ z : ℂ, krokPaczka c (krokPaczka c z) = z ^ 4)) := by
  unfold krokPaczka
  refine ⟨fun z => by ring, ?_⟩
  intro c hc h_all
  have h0 := h_all 0
  have h1 := h_all (-1)
  have hc0 : c ^ 2 + c = 0 := by
    have t : ((0 : ℂ) ^ 2 + c) ^ 2 + c = (0 : ℂ) ^ 4 := h0
    norm_num at t
    exact t
  have hc1 : (1 + c) ^ 2 + c = 1 := by
    have t : ((-1 : ℂ) ^ 2 + c) ^ 2 + c = (-1 : ℂ) ^ 4 := h1
    norm_num at t
    exact t
  have h2c : 2 * c = 0 := by linear_combination hc1 - hc0
  exact hc (mul_eq_zero.mp h2c |>.resolve_left two_ne_zero)

/-! ## 5. Bariera kontaktowa ciał-torusów i skurcz 3-piętrowego zoomu (rozdz. 23 i 24) -/

/-- **Odkrycie E** ✅ (rozdz. 23 i 24). Zgodna faza wewnątrz jednego ciała daje `(a + a)² = 4·a²`,
przeciwfaza dwóch ciał na styku daje `(a + (−a))² = 0`, a po 3 piętrach zoomu po pączkach okresu
`q` czynnik skurczu `(q²)³` wynosi co najmniej `64` dla `q ≥ 2` oraz `729` dla `q ≥ 3`. -/
theorem bariera_kontaktowa_i_skurcz_fraktalny
    (a : ℝ) (q2 q3 : ℕ) (hq2 : 2 ≤ q2) (hq3 : 3 ≤ q3) :
    (a + a) ^ 2 = 4 * a ^ 2 ∧
    (a + (-a)) ^ 2 = 0 ∧
    64 ≤ (q2 ^ 2) ^ 3 ∧
    729 ≤ (q3 ^ 2) ^ 3 := by
  refine ⟨by ring, by ring, ?_, ?_⟩
  · have h4 : 4 ≤ q2 ^ 2 := by nlinarith
    calc 64 = 4 ^ 3 := by norm_num
      _ ≤ (q2 ^ 2) ^ 3 := Nat.pow_le_pow_left h4 3
  · have h9 : 9 ≤ q3 ^ 2 := by nlinarith
    calc 729 = 9 ^ 3 := by norm_num
      _ ≤ (q3 ^ 2) ^ 3 := Nat.pow_le_pow_left h9 3

/-! ## 6. Dyskretny krok środkowy (Cayley / Implicit Midpoint) na sferze fazowej (rozdz. 24) -/

/-- Krok środkowy Cayleya o parametrze `a = ω·dt/2`. -/
noncomputable def krokCayleya (a : ℝ) (qp : ℝ × ℝ) : ℝ × ℝ :=
  (((1 - a ^ 2) * qp.1 + 2 * a * qp.2) / (1 + a ^ 2),
   (-2 * a * qp.1 + (1 - a ^ 2) * qp.2) / (1 + a ^ 2))

/-- **Zasada 0 dla kroku dyskretnego** ✅. Krok środkowy Cayleya zachowuje dokładnie normę
`q² + p²` dla każdego `a ∈ ℝ`, bez ręcznego dzielenia przez długość. -/
theorem krok_srodkowy_cayleya_norma (a q p : ℝ) :
    let qp1 := krokCayleya a (q, p)
    qp1.1 ^ 2 + qp1.2 ^ 2 = q ^ 2 + p ^ 2 := by
  dsimp only [krokCayleya]
  have hd : 1 + a ^ 2 ≠ 0 := by positivity
  field_simp [hd]
  ring

/-- **Ścisła odwracalność czasowa (`+dt ↔ −dt`)** ✅. Złożenie kroku `+a` z krokiem `−a`
odtwarza dokładnie punkt wyjścia `(q, p)`. -/
theorem krok_srodkowy_cayleya_odwracalnosc (a q p : ℝ) :
    krokCayleya (-a) (krokCayleya a (q, p)) = (q, p) := by
  unfold krokCayleya
  have hd : 1 + a ^ 2 ≠ 0 := by positivity
  have hd2 : 1 + (-a) ^ 2 ≠ 0 := by positivity
  ext <;> dsimp <;> field_simp [hd, hd2] <;> ring

/-! ## 7. Podwójny obieg spinora S³ → S² oraz I i II zasada kanału odpływu -/

/-- **Podwójny obieg spinora i niezmienniczość rzutu Hopfa** ✅ (rozdz. 15a, F.0). Dla pary
liczb zespolonych `(x₁ + i·y₁, x₂ + i·y₂)` rzut Hopfa na sferę `S²` ma długość równą kwadratowi
normy na `S³`, po jednym obiegu z holonomią pół obrotu (`ψ ↦ −ψ`) nie zmienia się na `S²`, mimo że
sam spinor zmienia znak, a wraca do `ψ` dopiero po dwóch obiegach. -/
theorem podwojny_obieg_spinora_hopf (x1 y1 x2 y2 : ℝ) :
    let s3 := x1 ^ 2 + y1 ^ 2 + x2 ^ 2 + y2 ^ 2
    let hx := 2 * (x1 * x2 + y1 * y2)
    let hy := 2 * (x1 * y2 - y1 * x2)
    let hz := x1 ^ 2 + y1 ^ 2 - (x2 ^ 2 + y2 ^ 2)
    let hx_neg := 2 * ((-x1) * (-x2) + (-y1) * (-y2))
    let hy_neg := 2 * ((-x1) * (-y2) - (-y1) * (-x2))
    let hz_neg := (-x1) ^ 2 + (-y1) ^ 2 - ((-x2) ^ 2 + (-y2) ^ 2)
    hx ^ 2 + hy ^ 2 + hz ^ 2 = s3 ^ 2 ∧
    (hx_neg = hx ∧ hy_neg = hy ∧ hz_neg = hz) ∧
    (-(-x1) = x1 ∧ -(-y1) = y1 ∧ -(-x2) = x2 ∧ -(-y2) = y2) := by
  dsimp only
  refine ⟨by ring, ⟨by ring, by ring, by ring⟩, ⟨by ring, by ring, by ring, by ring⟩⟩

/-- **I i II zasada kanału `odpływ`** ✅ (rozdz. 18 i 24). Przy niesprężystym wyrównaniu dwóch
prędkości/faz `v₁, v₂` do średniej `(v₁ + v₂)/2` suma energii mechanicznej i porcji przekazanej
do kanału `odpływ` jest dokładnie zachowana (I zasada), a porcja `odpływu` jest nieujemna (II zasada). -/
theorem bilans_odplywu_pierwsza_i_druga_zasada (v1 v2 : ℝ) :
    let v_sr := (v1 + v2) / 2
    let e_przed := (v1 ^ 2 + v2 ^ 2) / 2
    let e_po := v_sr ^ 2
    let d_odplyw := (v1 - v2) ^ 2 / 4
    e_po + d_odplyw = e_przed ∧ 0 ≤ d_odplyw := by
  dsimp only
  refine ⟨by ring, by positivity⟩

end LekcjaModulo.TorusFraktalHolonomia

open LekcjaModulo.TorusFraktalHolonomia in
section
#print axioms kardioida_nadwyzka_sin_kw
#print axioms kardioida_holonomii_jedna_piata
#print axioms prog_trwalosci_bohatera_3_1_K13
#print axioms podprzestrzen_zegara_i_pamieci_ortogonalna
#print axioms sprezyna_z_holonomia_lamie_jednorodnosc
#print axioms bariera_kontaktowa_i_skurcz_fraktalny
#print axioms krok_srodkowy_cayleya_norma
#print axioms krok_srodkowy_cayleya_odwracalnosc
#print axioms podwojny_obieg_spinora_hopf
#print axioms bilans_odplywu_pierwsza_i_druga_zasada
end
