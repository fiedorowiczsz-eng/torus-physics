/-
Copyright (c) 2026 Szymon Fiedorowicz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Szymon Fiedorowicz
-/
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Dodatek E. Atlas działań matematycznych na obwarzanku

Formalizacja kluczowych mostów dla Księgi III („Atlas Wszystkich Działań Matematycznych”):
1. Wzorzec fazowy `φ_{m,n}(θ₁, θ₂) = exp(i(mθ₁ + nθ₂))`: okresowość i przemiana
   mnożenia wzorców w dodawanie liczników obiegów.
2. Dyskretny rachunek różnicowy i operatorowy na tarczy `ZMod N`: każdy charakter
   addytywny `χ` jest funkcją własną przesunięcia i laplasjanu dyskretnego.
3. Splot cykliczny, jego przemienność oraz ścisłe twierdzenie o splocie: transformata
   Fouriera zamienia splot w mnożenie widm.
4. Przykład kombinatorycznej funkcji tworzącej z rozkładu zliczeń sum.
5. Relacja Weyla `T_a M = χ(a) · M T_a`: jak nieprzemienność wyrasta z samej kolejności
   przesunięcia i mnożenia przez fazę na jednym okręgu.
-/

set_option autoImplicit false

namespace LekcjaModulo.DodatekE_Atlas

open Complex Finset

/-! ## 1. Wzorce na obwarzanku `T²` -/

/-- Elementarny wzorzec falowy na obwarzanku `T²` o licznikach obiegów `(m, n) ∈ ℤ²`. -/
noncomputable def wzorzecT2 (m n : ℤ) (θ₁ θ₂ : ℝ) : ℂ :=
  Complex.exp (Complex.I * ((m : ℂ) * θ₁ + (n : ℂ) * θ₂))

/-- Wzorzec zerowy `(0, 0)` jest wszędzie równy jedynce. -/
theorem wzorzecT2_zero (θ₁ θ₂ : ℝ) : wzorzecT2 0 0 θ₁ θ₂ = 1 := by
  unfold wzorzecT2
  simp

/-- Przesunięcie dowolnego obiegu o całkowitą liczbę pełnych obrotów `2πk`
nie zmienia wartości wzorca `φ_{m,n}`. -/
theorem wzorzecT2_okresowy (m n k₁ k₂ : ℤ) (θ₁ θ₂ : ℝ) :
    wzorzecT2 m n (θ₁ + 2 * Real.pi * k₁) (θ₂ + 2 * Real.pi * k₂) =
      wzorzecT2 m n θ₁ θ₂ := by
  unfold wzorzecT2
  have hexp :
      Complex.I * ((m : ℂ) * ↑(θ₁ + 2 * Real.pi * (k₁ : ℝ)) +
          (n : ℂ) * ↑(θ₂ + 2 * Real.pi * (k₂ : ℝ))) =
        Complex.I * ((m : ℂ) * θ₁ + (n : ℂ) * θ₂) +
          ((m * k₁ + n * k₂ : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    ring
  rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Mnożenie dwóch wzorców na obwarzanku dodaje ich liczniki obiegów. -/
theorem wzorzecT2_mul (m₁ n₁ m₂ n₂ : ℤ) (θ₁ θ₂ : ℝ) :
    wzorzecT2 m₁ n₁ θ₁ θ₂ * wzorzecT2 m₂ n₂ θ₁ θ₂ =
      wzorzecT2 (m₁ + m₂) (n₁ + n₂) θ₁ θ₂ := by
  unfold wzorzecT2
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-! ## 2. Przesunięcie, laplasjan dyskretny i splot na tarczy `ZMod N` -/

/-- Operator przesunięcia pola na tarczy o `a` kroków. -/
def przesun {N : ℕ} (a : ZMod N) (f : ZMod N → ℂ) (x : ZMod N) : ℂ :=
  f (x + a)

/-- Dyskretny laplasjan różnicowy na tarczy `ZMod N`. -/
def laplasjanDyskr {N : ℕ} (f : ZMod N → ℂ) (x : ZMod N) : ℂ :=
  2 * f x - f (x + 1) - f (x - 1)

/-- Każdy charakter addytywny `χ` jest funkcją własną operatora przesunięcia. -/
theorem przesun_charakter_wlasny {N : ℕ} (χ : ZMod N → ℂ)
    (hχ : ∀ x y, χ (x + y) = χ x * χ y) (a x : ZMod N) :
    przesun a χ x = χ a * χ x := by
  unfold przesun
  rw [hχ x a, mul_comm]

/-- Każdy charakter addytywny `χ` jest funkcją własną laplasjanu dyskretnego,
dzięki czemu potęgi, pierwiastki i półgrupa ciepła działają bezpośrednio na widmie. -/
theorem laplasjan_charakter_wlasny {N : ℕ} (χ : ZMod N → ℂ)
    (hχ : ∀ x y, χ (x + y) = χ x * χ y) (x : ZMod N) :
    laplasjanDyskr χ x = (2 - χ 1 - χ (-1)) * χ x := by
  unfold laplasjanDyskr
  have hsub : x - 1 = x + (-1 : ZMod N) := sub_eq_add_neg x 1
  rw [hsub, hχ x 1, hχ x (-1)]
  ring

/-- Splot cykliczny dwóch pól na tarczy `ZMod N`. -/
def splot {N : ℕ} [NeZero N] (f g : ZMod N → ℂ) (x : ZMod N) : ℂ :=
  ∑ y : ZMod N, f y * g (x - y)

/-- Składowa transformaty Fouriera pola `f` przy charakterze `χ`. -/
def fourierChar {N : ℕ} [NeZero N] (χ : ZMod N → ℂ) (f : ZMod N → ℂ) : ℂ :=
  ∑ x : ZMod N, f x * χ (-x)

/-- Splot cykliczny na tarczy jest przemienny. -/
theorem splot_comm {N : ℕ} [NeZero N] (f g : ZMod N → ℂ) :
    splot f g = splot g f := by
  funext x
  unfold splot
  refine Finset.sum_equiv (Equiv.subLeft x) (fun _ => by simp) (fun y _ => ?_)
  change f y * g (x - y) = g (x - y) * f (x - (x - y))
  rw [sub_sub_cancel x y, mul_comm]

/-- Twierdzenie o splocie: transformata Fouriera zamienia splot cykliczny w mnożenie widm. -/
theorem twierdzenie_o_splocie {N : ℕ} [NeZero N] (χ : ZMod N → ℂ)
    (hχ : ∀ x y, χ (x + y) = χ x * χ y) (f g : ZMod N → ℂ) :
    fourierChar χ (splot f g) = fourierChar χ f * fourierChar χ g := by
  unfold fourierChar splot
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_equiv (Equiv.subRight y) (fun _ => by simp) (fun x _ => ?_)
  change f y * g (x - y) * χ (-x) = f y * χ (-y) * (g (x - y) * χ (-(x - y)))
  have hneg : -x = -(x - y) + (-y) := by ring
  rw [hneg, hχ (-(x - y)) (-y)]
  ring

/-- Przykład funkcji tworzącej z Atlasu: kwadrat wielomianu trzech stanów zlicza
liczby sposobów złożenia sumy `(1, 2, 3, 2, 1)` w amplitudach kolejnych częstotliwości. -/
theorem funkcja_tworzaca_trzy_kroki (z : ℂ) :
    (1 + z + z ^ 2) ^ 2 = 1 + 2 * z + 3 * z ^ 2 + 2 * z ^ 3 + z ^ 4 := by
  ring

/-! ## 3. Nieprzemienność z jednego okręgu (relacja Weyla) -/

/-- Operator mnożenia pola przez lokalną fazę charakteru `χ`. -/
def zegarOp {N : ℕ} (χ : ZMod N → ℂ) (f : ZMod N → ℂ) (x : ZMod N) : ℂ :=
  χ x * f x

/-- Relacja Weyla na dyskretnym torusie: złożenie przesunięcia z zegarem w odwrotnej
kolejności wprowadza dokładny czynnik fazowy `χ a`. -/
theorem relacja_weyla_torus_nieprzemienny {N : ℕ} (χ : ZMod N → ℂ)
    (hχ : ∀ x y, χ (x + y) = χ x * χ y) (a : ZMod N) (f : ZMod N → ℂ) :
    przesun a (zegarOp χ f) = fun x => χ a * zegarOp χ (przesun a f) x := by
  funext x
  unfold przesun zegarOp
  rw [hχ x a]
  ring

/-! ## 4. Ograniczenie sumy strzałek obrotu Weyla (`Dodatek F.12`) -/

/-- Tożsamość sumy geometrycznej dla mnożnika obrotu `z` na okręgu. -/
theorem geom_suma_jednostkowa (z : ℂ) (N : ℕ) :
    (z - 1) * (∑ k ∈ Finset.range N, z ^ k) = z ^ N - 1 := by
  induction N with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
      ring

/-- Dla kroku różnego od pełnego obrotu (`z ≠ 1`, `‖z‖ = 1`) średnia `N` strzałek
gaśnie jak `O(1 / N)` zgodnie z oszacowaniem sumy geometrycznej Weyla. -/
theorem weyl_srednia_strzalek_ograniczenie (z : ℂ) (hz : ‖z‖ = 1) (hz1 : z ≠ 1)
    (N : ℕ) (hN : 0 < N) :
    ‖(∑ k ∈ Finset.range N, z ^ k) / (N : ℂ)‖ ≤ 2 / ((N : ℝ) * ‖z - 1‖) := by
  have hnorm_mul :
      ‖z - 1‖ * ‖∑ k ∈ Finset.range N, z ^ k‖ = ‖z ^ N - 1‖ := by
    rw [← norm_mul, geom_suma_jednostkowa]
  have hbound : ‖z ^ N - 1‖ ≤ 2 := by
    calc ‖z ^ N - 1‖ = ‖z ^ N + (-1 : ℂ)‖ := by ring_nf
      _ ≤ ‖z ^ N‖ + ‖(-1 : ℂ)‖ := norm_add_le _ _
      _ = ‖z‖ ^ N + 1 := by simp [norm_pow]
      _ = 2 := by rw [hz]; norm_num
  have hmul_le : ‖z - 1‖ * ‖∑ k ∈ Finset.range N, z ^ k‖ ≤ 2 := hnorm_mul ▸ hbound
  have hz_pos : 0 < ‖z - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz1)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hdiv_le : ‖∑ k ∈ Finset.range N, z ^ k‖ ≤ 2 / ‖z - 1‖ :=
    (le_div_iff₀' hz_pos).mpr hmul_le
  rw [norm_div, Complex.norm_natCast, div_le_iff₀ hN_pos]
  have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
  have hrhs : 2 / ((N : ℝ) * ‖z - 1‖) * (N : ℝ) = 2 / ‖z - 1‖ := by
    field_simp [hN_ne]
  rw [hrhs]
  exact hdiv_le

/-- Gdy krok jest wymiernym ułamkiem zamykającym się w `1`, średnia stoi na `1`. -/
theorem weyl_wymierny_brak_gasniecia (N : ℕ) (hN : N ≠ 0) :
    (∑ _k ∈ Finset.range N, (1 : ℂ)) / (N : ℂ) = 1 := by
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  simp [hN_ne]

end LekcjaModulo.DodatekE_Atlas

open LekcjaModulo.DodatekE_Atlas in
section
#print axioms wzorzecT2_zero
#print axioms wzorzecT2_okresowy
#print axioms wzorzecT2_mul
#print axioms przesun_charakter_wlasny
#print axioms laplasjan_charakter_wlasny
#print axioms splot_comm
#print axioms twierdzenie_o_splocie
#print axioms funkcja_tworzaca_trzy_kroki
#print axioms relacja_weyla_torus_nieprzemienny
#print axioms geom_suma_jednostkowa
#print axioms weyl_srednia_strzalek_ograniczenie
#print axioms weyl_wymierny_brak_gasniecia
end
