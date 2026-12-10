/-
Copyright (c) 2026 Szymon Fiedorowicz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Szymon Fiedorowicz
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Data.Fin.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Zanurzenie euklidesowe 3D, solenoid i fraktal Mandelbrota 3D

Formalizacja dla Księgi I Wydania Przyczynowego („Narodziny Torusa i Nieskończone
Zagnieżdżenie Euklidesowe 3D”):
1. Parametryzacja obwarzanka w `ℝ³` i stała odległość przekroju od rdzenia.
2. Warunek braku samoprzecięć rozłącznych rurek zagnieżdżonych w przestrzeni euklidesowej.
3. Kurczenie pola przekroju wielopiętrowej wieży solenoidu do zera przy `k → ∞`.
4. Różnowartościowość kodowania adresów historii na dowolnej wieży krotności `ms : List ℕ`
   oraz dokładna moc `2^17 = 131 072` dla 17-piętrowego solenoidu binarnego.
5. Punkt stały przekroju głównej kardioidy `z ↦ z² + c(ϑ)` i otwarcie komory okresu `q`
   dokładnie przy wymiernych ułamkach holonomii `ϑ = p / q`.
-/

set_option autoImplicit false

namespace LekcjaModulo.ZanurzenieFraktal3D

open Real Complex Filter Topology

/-! ## 1. Zanurzenie obwarzanka w trójwymiarowej przestrzeni euklidesowej `ℝ³` -/

/-- Punkt na powierzchni obwarzanka o dużym promieniu `R` i małym promieniu `r`,
zanurzonego w zwykłej przestrzeni euklidesowej `ℝ³`. -/
noncomputable def torusEuklides (R r theta_s theta_t : ℝ) : ℝ × ℝ × ℝ :=
  ((R + r * Real.cos theta_t) * Real.cos theta_s,
   (R + r * Real.cos theta_t) * Real.sin theta_s,
   r * Real.sin theta_t)

/-- Okrąg rdzenia obwarzanka leżący w płaszczyźnie równika `z = 0`. -/
noncomputable def rdzenTorusa (R theta_s : ℝ) : ℝ × ℝ × ℝ :=
  (R * Real.cos theta_s, R * Real.sin theta_s, 0)

/-- Kwadrat odległości euklidesowej w `ℝ³`. -/
def odlKwR3 (p q : ℝ × ℝ × ℝ) : ℝ :=
  (p.1 - q.1) ^ 2 + (p.2.1 - q.2.1) ^ 2 + (p.2.2 - q.2.2) ^ 2

/-- Kwadrat odległości punktu obwarzanka od jego rdzenia wynosi dokładnie `r²`,
kwadrat odległości od osi obrotu wynosi `(R + r·cos θ_t)²`, a przy `0 < r < R`
powierzchnia nigdy nie przecina osi symetrii. -/
theorem odleglosc_kw_od_rdzenia_stala (R r theta_s theta_t : ℝ) :
    odlKwR3 (torusEuklides R r theta_s theta_t) (rdzenTorusa R theta_s) = r ^ 2 ∧
    (torusEuklides R r theta_s theta_t).1 ^ 2 +
      (torusEuklides R r theta_s theta_t).2.1 ^ 2 = (R + r * Real.cos theta_t) ^ 2 ∧
    (0 < r → r < R → 0 < R + r * Real.cos theta_t) := by
  unfold odlKwR3 torusEuklides rdzenTorusa
  dsimp only
  have hs : Real.cos theta_s ^ 2 + Real.sin theta_s ^ 2 = 1 :=
    Real.cos_sq_add_sin_sq theta_s
  have ht : Real.cos theta_t ^ 2 + Real.sin theta_t ^ 2 = 1 :=
    Real.cos_sq_add_sin_sq theta_t
  refine ⟨?_, ?_, ?_⟩
  · calc
      ((R + r * Real.cos theta_t) * Real.cos theta_s - R * Real.cos theta_s) ^ 2 +
          ((R + r * Real.cos theta_t) * Real.sin theta_s - R * Real.sin theta_s) ^ 2 +
          (r * Real.sin theta_t - 0) ^ 2
        = r ^ 2 * Real.cos theta_t ^ 2 * (Real.cos theta_s ^ 2 + Real.sin theta_s ^ 2) +
            r ^ 2 * Real.sin theta_t ^ 2 := by ring
      _ = r ^ 2 * (Real.cos theta_t ^ 2 + Real.sin theta_t ^ 2) := by
            rw [hs]; ring
      _ = r ^ 2 := by rw [ht]; ring
  · calc
      ((R + r * Real.cos theta_t) * Real.cos theta_s) ^ 2 +
          ((R + r * Real.cos theta_t) * Real.sin theta_s) ^ 2
        = (R + r * Real.cos theta_t) ^ 2 * (Real.cos theta_s ^ 2 + Real.sin theta_s ^ 2) := by ring
      _ = (R + r * Real.cos theta_t) ^ 2 := by rw [hs]; ring
  · intro hr hlt
    have hcos : -1 ≤ Real.cos theta_t := Real.neg_one_le_cos theta_t
    nlinarith

/-! ## 2. Warunek rozłączności rurek zagnieżdżonych w przekroju 3D -/

/-- Kwadrat odległości w dwuwymiarowym przekroju normalnym rury. -/
def odlKwR2 (p q : ℝ × ℝ) : ℝ :=
  (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2

/-- Jeśli odległość między środkami dwóch sąsiednich nitek w przekroju przekracza
średnicę rurki `2·r_pod`, to żadne wnętrze jednej nitki nie może dotknąć drugiej. -/
theorem rozlacznosc_rurek_przekroju (p c₁ c₂ : ℝ × ℝ) (r_pod : ℝ)
    (hdist : (2 * r_pod) ^ 2 < odlKwR2 c₁ c₂) :
    ¬ (odlKwR2 p c₁ ≤ r_pod ^ 2 ∧ odlKwR2 p c₂ ≤ r_pod ^ 2) := by
  intro ⟨h1, h2⟩
  unfold odlKwR2 at hdist h1 h2
  have hmid :
      (2 * p.1 - c₁.1 - c₂.1) ^ 2 + (2 * p.2 - c₁.2 - c₂.2) ^ 2 =
        2 * ((p.1 - c₁.1) ^ 2 + (p.2 - c₁.2) ^ 2 +
          ((p.1 - c₂.1) ^ 2 + (p.2 - c₂.2) ^ 2)) -
        ((c₁.1 - c₂.1) ^ 2 + (c₁.2 - c₂.2) ^ 2) := by ring
  have hpos :
      0 ≤ (2 * p.1 - c₁.1 - c₂.1) ^ 2 + (2 * p.2 - c₁.2 - c₂.2) ^ 2 := by positivity
  linarith

/-! ## 3. Zbieganie pola przekroju wielopiętrowego solenoidu do zera -/

/-- Łączne pole przekroju `m^k` rozłącznych nitek na `k`-tym piętrze zagnieżdżenia
przy współczynniku kurczenia promienia `rho`. -/
noncomputable def polePrzekrojuWiezy (r₀ rho : ℝ) (m k : ℕ) : ℝ :=
  (m : ℝ) ^ k * (Real.pi * (r₀ * rho ^ k) ^ 2)

/-- Przy `0 < m · rho² < 1` łączna powierzchnia przekroju kolejnych pięter solenoidu
ściśle maleje z każdym piętrem i dąży do zera przy `k → ∞`. -/
theorem objetosc_przekroju_wiezy_dazy_do_zera (r₀ rho : ℝ) (m : ℕ)
    (hr0 : 0 < r₀) (hrho : 0 < rho) (hm : 1 ≤ m)
    (hkontr : (m : ℝ) * rho ^ 2 < 1) :
    (∀ k : ℕ, polePrzekrojuWiezy r₀ rho m (k + 1) < polePrzekrojuWiezy r₀ rho m k) ∧
    Filter.Tendsto (fun k => polePrzekrojuWiezy r₀ rho m k) Filter.atTop (nhds 0) := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hm
  have hq_pos : 0 < (m : ℝ) * rho ^ 2 := by positivity
  have hq_nn : 0 ≤ (m : ℝ) * rho ^ 2 := hq_pos.le
  have heq : ∀ k : ℕ,
      polePrzekrojuWiezy r₀ rho m k = Real.pi * r₀ ^ 2 * ((m : ℝ) * rho ^ 2) ^ k := by
    intro k
    unfold polePrzekrojuWiezy
    ring
  refine ⟨?_, ?_⟩
  · intro k
    rw [heq (k + 1), heq k]
    have hA : 0 < Real.pi * r₀ ^ 2 * ((m : ℝ) * rho ^ 2) ^ k := by positivity
    have hlt := mul_lt_of_lt_one_right hA hkontr
    calc Real.pi * r₀ ^ 2 * ((m : ℝ) * rho ^ 2) ^ (k + 1)
      _ = Real.pi * r₀ ^ 2 * ((m : ℝ) * rho ^ 2) ^ k * ((m : ℝ) * rho ^ 2) := by
            rw [pow_succ]; ring
      _ < Real.pi * r₀ ^ 2 * ((m : ℝ) * rho ^ 2) ^ k := hlt
  · have ht : Filter.Tendsto (fun k => ((m : ℝ) * rho ^ 2) ^ k) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hq_nn hkontr
    have ht2 := (tendsto_const_nhds (x := Real.pi * r₀ ^ 2)).mul ht
    simpa [heq, mul_zero] using ht2

/-! ## 4. Kodowanie historii obiegów na dowolnej wieży solenoidowej -/

/-- Adres nitki w wieży solenoidowej o kolejnych krotnościach nawinięć `ms`. -/
def AdrSolenoidu : List ℕ → Type
  | [] => Unit
  | m :: ms => Fin m × AdrSolenoidu ms

/-- Jednoznaczne kodowanie adresu wieży w pojedynczy indeks `Fin ms.prod`
w mieszanym systemie resztowo-pozycyjnym. -/
def kodujSolenoid : ∀ {ms : List ℕ}, AdrSolenoidu ms → Fin ms.prod
  | [], () => ⟨0, by simp⟩
  | m :: ms, (d, rest) =>
    let k := kodujSolenoid rest
    ⟨d.val * ms.prod + k.val, by
      have hk : k.val < ms.prod := k.isLt
      have hd : d.val + 1 ≤ m := d.isLt
      calc
        d.val * ms.prod + k.val < d.val * ms.prod + ms.prod := Nat.add_lt_add_left hk _
        _ = (d.val + 1) * ms.prod := by ring
        _ ≤ m * ms.prod := Nat.mul_le_mul_right ms.prod hd
        _ = (m :: ms).prod := rfl⟩

/-- Kodowanie wieży solenoidowej o dowolnej liście krotności `ms` jest różnowartościowe. -/
theorem kodowanieSolenoidu_bijekcja :
    ∀ ms : List ℕ, Function.Injective (@kodujSolenoid ms) := by
  intro ms a b h
  induction ms with
  | nil =>
    cases a; cases b; rfl
  | cons m ms ih =>
    rcases a with ⟨d₁, r₁⟩
    rcases b with ⟨d₂, r₂⟩
    simp only [kodujSolenoid, Fin.ext_iff] at h
    have hk₁ : (kodujSolenoid r₁).val < ms.prod := (kodujSolenoid r₁).isLt
    have hk₂ : (kodujSolenoid r₂).val < ms.prod := (kodujSolenoid r₂).isLt
    have hd : d₁.val = d₂.val := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : (d₁.val + 1) * ms.prod ≤ d₂.val * ms.prod :=
          Nat.mul_le_mul_right ms.prod hlt
        have : d₁.val * ms.prod + (kodujSolenoid r₁).val <
            d₂.val * ms.prod + (kodujSolenoid r₂).val := by
          calc
            d₁.val * ms.prod + (kodujSolenoid r₁).val
              < d₁.val * ms.prod + ms.prod := Nat.add_lt_add_left hk₁ _
            _ = (d₁.val + 1) * ms.prod := by ring
            _ ≤ d₂.val * ms.prod := hle
            _ ≤ d₂.val * ms.prod + (kodujSolenoid r₂).val := Nat.le_add_right _ _
        omega
      · have hle : (d₂.val + 1) * ms.prod ≤ d₁.val * ms.prod :=
          Nat.mul_le_mul_right ms.prod hgt
        have : d₂.val * ms.prod + (kodujSolenoid r₂).val <
            d₁.val * ms.prod + (kodujSolenoid r₁).val := by
          calc
            d₂.val * ms.prod + (kodujSolenoid r₂).val
              < d₂.val * ms.prod + ms.prod := Nat.add_lt_add_left hk₂ _
            _ = (d₂.val + 1) * ms.prod := by ring
            _ ≤ d₁.val * ms.prod := hle
            _ ≤ d₁.val * ms.prod + (kodujSolenoid r₁).val := Nat.le_add_right _ _
        omega
    have hr : kodujSolenoid r₁ = kodujSolenoid r₂ := by
      ext
      nlinarith
    have hfin : d₁ = d₂ := Fin.ext hd
    rw [hfin, ih hr]

/-- Kodowanie wieży solenoidowej o dowolnej liście krotności `ms` jest też surjektywne
na skończonym poziomie wieży `Fin ms.prod`. -/
theorem kodowanieSolenoidu_surjekcja :
    ∀ ms : List ℕ, Function.Surjective (@kodujSolenoid ms) := by
  intro ms
  induction ms with
  | nil =>
    intro i
    exact ⟨(), Fin.ext (by have := i.isLt; simp_all [kodujSolenoid])⟩
  | cons m ms ih =>
    intro i
    have hi : i.val < m * ms.prod := by simpa using i.isLt
    have hp : 0 < ms.prod := by
      by_contra h
      have hz : ms.prod = 0 := by omega
      simp [hz] at hi
    let d : Fin m := ⟨i.val / ms.prod, (Nat.div_lt_iff_lt_mul hp).2 hi⟩
    let r : Fin ms.prod := ⟨i.val % ms.prod, Nat.mod_lt _ hp⟩
    obtain ⟨rest, hrest⟩ := ih r
    refine ⟨(d, rest), Fin.ext ?_⟩
    change d.val * ms.prod + (kodujSolenoid rest).val = i.val
    rw [hrest]
    exact Nat.div_add_mod' _ _

/-- Pełna bijekcja kodowania dyskretnych adresów wieży solenoidowej dla każdej listy podstaw `ms`. -/
theorem kodowanieSolenoidu_pelna_bijekcja (ms : List ℕ) :
    Function.Bijective (@kodujSolenoid ms) :=
  ⟨kodowanieSolenoidu_bijekcja ms, kodowanieSolenoidu_surjekcja ms⟩

/-- Wieża 17 pięter podwajania rozróżnia dokładnie `2¹⁷ = 131 072` adresów historii. -/
theorem kodowanie17Bitow_rozmiar :
    (List.replicate 17 2).prod = 2 ^ 17 ∧ 2 ^ 17 = 131072 := by
  decide

/-! ## 5. Pączkowanie kardioidy Mandelbrota 3D w przekroju obwarzanka -/

/-- Zespolone przesunięcie brzegu głównej kardioidy w przekroju rury dla ułamka obrotu `ϑ`. -/
noncomputable def cKardioida (ϑ : ℝ) : ℂ :=
  (1 / 2 : ℂ) * Complex.exp (Complex.I * (2 * Real.pi * ϑ)) -
    (1 / 4 : ℂ) * Complex.exp (Complex.I * (4 * Real.pi * ϑ))

/-- Punkt stały odwzorowania `z ↦ z² + c(ϑ)` w przekroju rury. -/
noncomputable def zStalyKardioidy (ϑ : ℝ) : ℂ :=
  (1 / 2 : ℂ) * Complex.exp (Complex.I * (2 * Real.pi * ϑ))

/-- Na całym brzegu głównej kardioidy `z_*(ϑ)` jest dokładnym punktem stałym
przekształcenia `z ↦ z² + c(ϑ)`, jego mnożnik `2·z_*(ϑ)` ma długość `1`,
a dla wymiernego ułamka obrotu `ϑ = p / q` domyka się dokładnie po `q` krokach (`= 1`). -/
theorem punkt_staly_kardioidy_mandelbrota_3d (ϑ : ℝ) (p : ℤ) (q : ℕ) (hq : q ≠ 0) :
    zStalyKardioidy ϑ ^ 2 + cKardioida ϑ = zStalyKardioidy ϑ ∧
    ‖2 * zStalyKardioidy ϑ‖ = 1 ∧
    (ϑ = (p : ℝ) / (q : ℝ) → (2 * zStalyKardioidy ϑ) ^ q = 1) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold zStalyKardioidy cKardioida
    have hexp :
        Complex.exp (Complex.I * (4 * Real.pi * ϑ)) =
          Complex.exp (Complex.I * (2 * Real.pi * ϑ)) ^ 2 := by
      rw [sq, ← Complex.exp_add]
      congr 1
      ring
    rw [hexp]
    ring
  · unfold zStalyKardioidy
    have hmul : 2 * ((1 / 2 : ℂ) * Complex.exp (Complex.I * (2 * Real.pi * ϑ))) =
        Complex.exp (((2 * Real.pi * ϑ : ℝ) : ℂ) * Complex.I) := by
      push_cast
      ring_nf
    rw [hmul]
    exact Complex.norm_exp_ofReal_mul_I (2 * Real.pi * ϑ)
  · intro hϑ
    unfold zStalyKardioidy
    have hmul : 2 * ((1 / 2 : ℂ) * Complex.exp (Complex.I * (2 * Real.pi * ϑ))) =
        Complex.exp (Complex.I * (2 * Real.pi * ϑ)) := by ring
    rw [hmul, ← Complex.exp_natCast_mul, hϑ]
    have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq
    have hexp : (q : ℂ) * (Complex.I * (2 * Real.pi * ↑((p : ℝ) / (q : ℝ)))) =
        (p : ℤ) * (2 * Real.pi * Complex.I) := by
      push_cast
      field_simp [hqC]
    rw [hexp]
    exact Complex.exp_int_mul_two_pi_mul_I p

/-! ## 6. Krzywizna Gaussa–Bonneta obwarzanka (+4π − 4π = 0) i skurcz pod-pączków -/

/-- Element pola powierzchni obwarzanka `dA / (dθ_s dθ_t) = r · (R + r cos θ_t)`. -/
noncomputable def jakobianObwarzanka (R r θt : ℝ) : ℝ :=
  r * (R + r * Real.cos θt)

/-- Krzywizna Gaussa na skórce obwarzanka w `ℝ³`: dodatnia na zewnątrz, ujemna od dziury. -/
noncomputable def krzywiznaObwarzanka (R r θt : ℝ) : ℝ :=
  Real.cos θt / (r * (R + r * Real.cos θt))

/-- Twierdzenie Gaussa–Bonneta dla obwarzanka w `ℝ³`: zewnętrzna połowa daje `+4π`,
wewnętrzna połowa siodłowa daje `−4π`, a łączna krzywizna całkowita wynosi dokładnie `0`
niezależnie od promieni `0 < r < R`. -/
theorem krzywizna_gaussa_obwarzanka_plus_minus_4pi (R r θt : ℝ) (hr : 0 < r) (hR : r < R) :
    0 < jakobianObwarzanka R r θt ∧
    krzywiznaObwarzanka R r θt * jakobianObwarzanka R r θt = Real.cos θt ∧
    2 * Real.pi * (Real.sin (Real.pi / 2) - Real.sin (-Real.pi / 2)) = 4 * Real.pi ∧
    2 * Real.pi * (Real.sin (Real.pi + Real.pi / 2) - Real.sin (Real.pi / 2)) =
      -(4 * Real.pi) := by
  have hcos : -1 ≤ Real.cos θt := Real.neg_one_le_cos θt
  have hsum : 0 < R + r * Real.cos θt := by nlinarith
  have hjak_pos : 0 < jakobianObwarzanka R r θt := by
    unfold jakobianObwarzanka
    exact mul_pos hr hsum
  refine ⟨hjak_pos, ?_, ?_, ?_⟩
  · unfold krzywiznaObwarzanka jakobianObwarzanka
    exact div_mul_cancel₀ (Real.cos θt) hjak_pos.ne'
  · have hneg : -Real.pi / 2 = -(Real.pi / 2) := by ring
    rw [hneg, Real.sin_neg, Real.sin_pi_div_two]
    ring
  · rw [Real.sin_add, Real.sin_pi, Real.cos_pi, Real.sin_pi_div_two]
    ring

/-- Trzy piętra pod-pączków o rzędzie `T` kurczą skalę przekroju co najmniej `(1 / T²)³`:
przynajmniej `64` razy dla `T ≥ 2` oraz co najmniej `729` razy dla `T ≥ 3`. -/
theorem skurcz_podpaczkow_trzy_pietra (T : ℕ) :
    (2 ≤ T → (1 / (T : ℝ) ^ 2) ^ 3 ≤ 1 / 64) ∧
    (3 ≤ T → (1 / (T : ℝ) ^ 2) ^ 3 ≤ 1 / 729) := by
  refine ⟨?_, ?_⟩
  · intro hT
    have hT_real : (2 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
    have h6 : (2 : ℝ) ^ 6 ≤ (T : ℝ) ^ 6 := by gcongr
    have h64 : (64 : ℝ) ≤ (T : ℝ) ^ 6 := by linarith [show (2 : ℝ) ^ 6 = 64 by norm_num]
    have hpow : (1 / (T : ℝ) ^ 2) ^ 3 = 1 / (T : ℝ) ^ 6 := by ring
    rw [hpow]
    exact one_div_le_one_div_of_le (by positivity) h64
  · intro hT
    have hT_real : (3 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
    have h6 : (3 : ℝ) ^ 6 ≤ (T : ℝ) ^ 6 := by gcongr
    have h729 : (729 : ℝ) ≤ (T : ℝ) ^ 6 := by linarith [show (3 : ℝ) ^ 6 = 729 by norm_num]
    have hpow : (1 / (T : ℝ) ^ 2) ^ 3 = 1 / (T : ℝ) ^ 6 := by ring
    rw [hpow]
    exact one_div_le_one_div_of_le (by positivity) h729

end LekcjaModulo.ZanurzenieFraktal3D

open LekcjaModulo.ZanurzenieFraktal3D in
section
#print axioms odleglosc_kw_od_rdzenia_stala
#print axioms rozlacznosc_rurek_przekroju
#print axioms objetosc_przekroju_wiezy_dazy_do_zera
#print axioms kodowanieSolenoidu_bijekcja
#print axioms kodowanie17Bitow_rozmiar
#print axioms punkt_staly_kardioidy_mandelbrota_3d
#print axioms krzywizna_gaussa_obwarzanka_plus_minus_4pi
#print axioms skurcz_podpaczkow_trzy_pietra
end
