import LekcjaModulo.FrobeniusAnalityka

/-!
# Ten sam szereg formalny i analityczny

Bezpośrednie sumowanie współczynników `curveZeta` na dysku ‖u‖ < 1/p.
Rozkład na dwa szeregi geometryczne unika nieuprawnionego podstawiania
liczby zespolonej do dowolnego formalnego szeregu.
-/

namespace LekcjaModulo.FrobeniusSzeregZbiezny

open PowerSeries FrobeniusDzeta FrobeniusDzetaKrzywej FrobeniusPunktyDzeta
open FrobeniusAnalityka

variable (p : ℕ) [hp : Fact p.Prime]

noncomputable def geometricWeight : ℂ :=
  ((p : ℂ) + 1 - RHObwarzanek.ap p) / ((p : ℂ) - 1)

lemma prime_cast_sub_one_ne_zero : (p : ℂ) - 1 ≠ 0 := by
  have h : (p : ℂ) ≠ 1 := by exact_mod_cast hp.out.ne_one
  exact sub_ne_zero.mpr h

/-- Rozkład formalnej dzety na stałą oraz różnicę dwóch szeregów geometrycznych. -/
theorem curveZeta_eq_geometric (hodd : p ≠ 2) :
    curveZeta p = 1 + C (geometricWeight p) * (geometric (p : ℂ) - geometric 1) := by
  rw [curveZeta_eq_rational p hodd]
  symm
  apply (eq_mul_inv_iff_mul_eq (by simp :
    constantCoeff ((1 - X) * (1 - C (p : ℂ) * X) : PowerSeries ℂ) ≠ 0)).mpr
  have hpG := geometric_mul_linear (p : ℂ)
  have h1G := geometric_mul_linear (1 : ℂ)
  simp only [linearFactor, map_one, one_mul] at hpG h1G
  let D : PowerSeries ℂ := (1 - X) * (1 - C (p : ℂ) * X)
  have hpD : geometric (p : ℂ) * D = 1 - X := by
    calc
      _ = (geometric (p : ℂ) * (1 - C (p : ℂ) * X)) * (1 - X) := by dsimp [D]; ring
      _ = 1 - X := by rw [hpG, one_mul]
  have h1D : geometric 1 * D = 1 - C (p : ℂ) * X := by
    calc
      _ = (geometric 1 * (1 - X)) * (1 - C (p : ℂ) * X) := by dsimp [D]; ring
      _ = 1 - C (p : ℂ) * X := by rw [h1G, one_mul]
  have hc : geometricWeight p * ((p : ℂ) - 1) = (p : ℂ) + 1 - RHObwarzanek.ap p :=
    div_mul_cancel₀ _ (prime_cast_sub_one_ne_zero p)
  have hC : (C (geometricWeight p) : PowerSeries ℂ) * (C (p : ℂ) - 1) =
      C (p : ℂ) + 1 - C (RHObwarzanek.ap p : ℂ) := by
    simpa only [map_mul, map_sub, map_add, map_one] using congrArg (C (R := ℂ)) hc
  change (1 + C (geometricWeight p) * (geometric (p : ℂ) - geometric 1)) * D = _
  calc
    _ = D + C (geometricWeight p) * (geometric (p : ℂ) * D - geometric 1 * D) := by ring
    _ = D + C (geometricWeight p) * ((1 - X) - (1 - C (p : ℂ) * X)) := by rw [hpD, h1D]
    _ = D + (C (geometricWeight p) * (C (p : ℂ) - 1)) * X := by ring
    _ = 1 - C (RHObwarzanek.ap p : ℂ) * X + C (p : ℂ) * X ^ 2 := by rw [hC]; dsimp [D]; ring

/-- Jawne współczynniki całej formalnej dzety (nie są to liczby punktów N_n). -/
theorem curveZeta_coeff (hodd : p ≠ 2) (n : ℕ) :
    coeff n (curveZeta p) = (if n = 0 then 1 else 0) +
      geometricWeight p * ((p : ℂ) ^ n - 1) := by
  rw [curveZeta_eq_geometric p hodd]
  simp [coeff_C_mul, geometric, coeff_one]

/-- Współczynniki tego samego formalnego szeregu sumują się do funkcji wymiernej. -/
theorem curveZeta_coeff_hasSum (hodd : p ≠ 2) {u : ℂ}
    (hu : ‖u‖ < (p : ℝ)⁻¹) :
    HasSum (fun n : ℕ => coeff n (curveZeta p) * u ^ n) (rationalZeta p u) := by
  have hreg := regular_on_disk p hu
  have hpu : ‖(p : ℂ) * u‖ < 1 := by
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
    have h := (lt_div_iff₀ hp0).mp (show ‖u‖ < 1 / (p : ℝ) by simpa using hu)
    simpa [norm_mul, mul_comm] using h
  have hu1 : ‖u‖ < 1 := by
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.out.one_le
    have h : (p : ℝ) * ‖u‖ < 1 := by simpa [norm_mul] using hpu
    nlinarith [norm_nonneg u]
  have h0 : HasSum (fun n : ℕ => if n = 0 then (1 : ℂ) else 0) 1 := by
    simpa using (hasSum_ite_eq 0 (1 : ℂ))
  have H := h0.add (((hasSum_geometric_of_norm_lt_one hpu).sub
    (hasSum_geometric_of_norm_lt_one hu1)).mul_left (geometricWeight p))
  convert H using 1
  · ext n
    rw [curveZeta_coeff p hodd n]
    by_cases hn : n = 0
    · subst n; simp
    · simp [hn, mul_pow]; ring
  · unfold rationalZeta geometricWeight
    have hpu' : 1 - u * (p : ℂ) ≠ 0 := by
      simpa only [mul_comm] using factor_ne_zero hpu
    field_simp [factor_ne_zero hu1, factor_ne_zero hpu, hpu', prime_cast_sub_one_ne_zero p]
    ring

/-- Szereg formalny i definicja wykładnicza mają tę samą wartość analityczną. -/
theorem curveZeta_coeff_hasSum_analytic (hodd : p ≠ 2) {u : ℂ}
    (hu : ‖u‖ < (p : ℝ)⁻¹) :
    HasSum (fun n : ℕ => coeff n (curveZeta p) * u ^ n) (analyticZeta p u) := by
  rw [analyticZeta_eq_rational p hodd hu]
  exact curveZeta_coeff_hasSum p hodd hu

#print axioms curveZeta_eq_geometric
#print axioms curveZeta_coeff_hasSum
#print axioms curveZeta_coeff_hasSum_analytic

end LekcjaModulo.FrobeniusSzeregZbiezny
