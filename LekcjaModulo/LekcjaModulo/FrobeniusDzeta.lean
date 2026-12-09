import Mathlib.RingTheory.PowerSeries.Log
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-!
# Formalna dzeta i jawne liczby punktów

`N : ℕ → ℂ` jest niezależnym ciągiem danych. `zetaSeries N` oznacza formalny
szereg exp(∑_{n≥1} N_n T^n/n), zdefiniowany przez podstawienie do eksponenty
Mathlib. Nie definiujemy N_n jako p^n+1−α^n−β^n.

Główne twierdzenie daje równoważność ilorazu
(1−aT+pT²)/((1−T)(1−pT)) i jawnej formuły współczynników dla n>0,
przy α+β=a oraz αβ=p. W ilorazie używamy odwrotności formalnego szeregu;
mianownik ma wyraz stały 1, więc jest odwracalny.

Jest to algebraiczny most nad ℂ, niewymagający zbieżności analitycznej ani
pierwszości p. Zastosowanie do krzywej wymaga OSOBNEGO dowodu, że rzeczywiste
zliczenie #E(𝔽_(p^n)) spełnia hipotezę o N_n. Moduł nie dowodzi tego zliczenia,
nie konstruuje rozszerzeń ciał i nie dowodzi klasycznej hipotezy Riemanna.
-/

namespace LekcjaModulo.FrobeniusDzeta
open PowerSeries
open scoped PowerSeries

noncomputable def formalExp (f : PowerSeries ℂ) : PowerSeries ℂ := (PowerSeries.exp ℂ).subst f

lemma formalExp_constant {f : PowerSeries ℂ} (hf : constantCoeff f = 0) :
    constantCoeff (formalExp f) = 1 := by
  unfold formalExp
  rw [constantCoeff_eq, constantCoeff_subst_of_constantCoeff_zero hf]
  simp

lemma formalExp_derivative {f : PowerSeries ℂ} (hf : constantCoeff f = 0) :
    derivative (formalExp f) = formalExp f * derivative f := by
  exact (derivative_subst (HasSubst.of_constantCoeff_zero' hf)).trans (by rw [derivative_exp]; rfl)

lemma formalExp_unique {f g : PowerSeries ℂ} (hf : constantCoeff f = 0)
    (hg : constantCoeff g = 1) (hd : derivative g = g * derivative f) :
    g = formalExp f := by
  let E := formalExp f
  have hE : constantCoeff E = 1 := formalExp_constant hf
  have hEi : E * E⁻¹ = 1 := PowerSeries.mul_inv_cancel E (by rw [hE]; exact one_ne_zero)
  have hi : E⁻¹ ^ 2 * E = E⁻¹ := by
    calc
      _ = E⁻¹ * (E * E⁻¹) := by ring
      _ = E⁻¹ := by rw [hEi, mul_one]
  have hD : derivative (g * E⁻¹) = derivative (1 : PowerSeries ℂ) := by
    rw [Derivation.leibniz, derivative_inv', hd, formalExp_derivative hf]
    simp only [smul_eq_mul, derivative_one]
    calc
      _ = g * derivative f * E⁻¹ - g * derivative f * (E⁻¹ ^ 2 * E) := by ring
      _ = 0 := by rw [hi]; ring
  have h : g * E⁻¹ = 1 := derivative.ext hD (by simp [constantCoeff_inv, hg, hE])
  have hh := congrArg (fun x : PowerSeries ℂ => x * E) h
  calc
    g = (g * E⁻¹) * E := by rw [mul_assoc, mul_comm E⁻¹ E, hEi, mul_one]
    _ = E := by simpa using hh

lemma formalExp_add {f g : PowerSeries ℂ}
    (hf : constantCoeff f = 0) (hg : constantCoeff g = 0) :
    formalExp (f + g) = formalExp f * formalExp g := by
  symm
  apply formalExp_unique (by simp [hf,hg])
  · simp [formalExp_constant hf, formalExp_constant hg]
  · rw [Derivation.leibniz, formalExp_derivative hf, formalExp_derivative hg, map_add]
    simp only [smul_eq_mul]
    ring

lemma formalExp_zero : formalExp (0 : PowerSeries ℂ) = 1 := by
  symm
  apply formalExp_unique (by simp) (by simp)
  simp

lemma formalExp_injective {f g : PowerSeries ℂ}
    (hf : constantCoeff f = 0) (hg : constantCoeff g = 0)
    (h : formalExp f = formalExp g) : f = g := by
  apply derivative.ext _ (hf.trans hg.symm)
  have hd := congrArg derivative h
  rw [formalExp_derivative hf, formalExp_derivative hg, h] at hd
  have he : constantCoeff (formalExp g) ≠ 0 := by rw [formalExp_constant hg]; exact one_ne_zero
  have hi := PowerSeries.inv_mul_cancel (formalExp g) he
  have hd' := congrArg (fun x : PowerSeries ℂ => (formalExp g)⁻¹ * x) hd
  simpa only [← mul_assoc, hi, one_mul] using hd'


noncomputable def linearFactor (c : ℂ) : PowerSeries ℂ := 1 - C c * X
noncomputable def geometric (c : ℂ) : PowerSeries ℂ := mk fun n => c ^ n
noncomputable def logarithmicFactor (c : ℂ) : PowerSeries ℂ := mk fun n => -(c ^ n) / (n : ℂ)

lemma geometric_mul_linear (c : ℂ) : geometric c * linearFactor c = 1 := by
  have h := congrArg (rescale c) (mk_one_mul_one_sub_eq_one ℂ)
  simpa [geometric, linearFactor, rescale_mk, rescale_X] using h

lemma logarithmicFactor_constant (c : ℂ) : constantCoeff (logarithmicFactor c) = 0 := by
  simp [logarithmicFactor, ← coeff_zero_eq_constantCoeff_apply]

lemma logarithmicFactor_derivative (c : ℂ) :
    derivative (logarithmicFactor c) = -C c * geometric c := by
  ext n
  rw [coeff_derivative]
  simp only [logarithmicFactor, geometric, coeff_mk, neg_mul, map_neg, coeff_C_mul]
  have hn : (n + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  rw [Nat.cast_add, Nat.cast_one, div_mul_cancel₀ _ hn, pow_succ]
  ring

lemma formalExp_logarithmicFactor (c : ℂ) :
    formalExp (logarithmicFactor c) = linearFactor c := by
  symm
  apply formalExp_unique (logarithmicFactor_constant c)
  · simp [linearFactor]
  · rw [logarithmicFactor_derivative]
    have h : geometric c * (1 - C c * X) = 1 := geometric_mul_linear c
    simp only [linearFactor, map_sub, derivative_one, derivative_C_mul_X]
    calc
      0 - C c = -C c * 1 := by ring
      _ = -C c * (geometric c * (1 - C c * X)) := by rw [h]
      _ = (1 - C c * X) * (-C c * geometric c) := by ring

/-- Formal logarithmic generating series of independently supplied counts.
The coefficient at zero is zero by division by zero in the coefficient field. -/
noncomputable def countLog (N : ℕ → ℂ) : PowerSeries ℂ := mk fun n => N n / (n : ℂ)

/-- The usual formal zeta series exp(sum_{n>=1} N_n T^n/n). -/
noncomputable def zetaSeries (N : ℕ → ℂ) : PowerSeries ℂ := formalExp (countLog N)

lemma countLog_constant (N : ℕ → ℂ) : constantCoeff (countLog N) = 0 := by
  simp [countLog, ← coeff_zero_eq_constantCoeff_apply]

lemma countLog_of_counts (N : ℕ → ℂ) (p α β : ℂ)
    (hcounts : ∀ n : ℕ, 0 < n → N n = p ^ n + 1 - α ^ n - β ^ n) :
    countLog N = logarithmicFactor α + logarithmicFactor β -
      logarithmicFactor 1 - logarithmicFactor p := by
  ext n
  by_cases hn : n = 0
  · subst n
    simp [countLog, logarithmicFactor]
  · simp only [countLog, logarithmicFactor, map_add, map_sub, coeff_mk, one_pow]
    rw [hcounts n (Nat.pos_of_ne_zero hn)]
    ring

/-- Cross-multiplied zeta formula. The point-count identity is an explicit hypothesis,
not the definition of the independent sequence N. -/
theorem zeta_mul_denominator_of_counts (N : ℕ → ℂ) (p a α β : ℂ)
    (hcounts : ∀ n : ℕ, 0 < n → N n = p ^ n + 1 - α ^ n - β ^ n)
    (hsum : α + β = a) (hprod : α * β = p) :
    zetaSeries N * ((1 - X) * (1 - C p * X)) = 1 - C a * X + C p * X ^ 2 := by
  have h0 := countLog_constant N
  have h1 := logarithmicFactor_constant (1 : ℂ)
  have hp := logarithmicFactor_constant p
  have hα := logarithmicFactor_constant α
  have hβ := logarithmicFactor_constant β
  have hsplit : countLog N + (logarithmicFactor 1 + logarithmicFactor p) =
      logarithmicFactor α + logarithmicFactor β := by
    rw [countLog_of_counts N p α β hcounts]
    ring
  have hexp := congrArg formalExp hsplit
  rw [formalExp_add h0 (by simp [h1,hp]), formalExp_add h1 hp,
    formalExp_add hα hβ, formalExp_logarithmicFactor,
    formalExp_logarithmicFactor, formalExp_logarithmicFactor,
    formalExp_logarithmicFactor] at hexp
  change zetaSeries N * (linearFactor 1 * linearFactor p) =
    linearFactor α * linearFactor β at hexp
  simp only [linearFactor, map_one, one_mul] at hexp
  rw [hexp]
  have hsumC : C α + C β = (C a : PowerSeries ℂ) := by rw [← map_add, hsum]
  have hprodC : C α * C β = (C p : PowerSeries ℂ) := by rw [← map_mul, hprod]
  linear_combination -(X : PowerSeries ℂ) * hsumC + X ^ 2 * hprodC

/-- Full equality in the ring of formal power series; no analytic convergence is needed. -/
theorem zeta_eq_rational_of_counts (N : ℕ → ℂ) (p a α β : ℂ)
    (hcounts : ∀ n : ℕ, 0 < n → N n = p ^ n + 1 - α ^ n - β ^ n)
    (hsum : α + β = a) (hprod : α * β = p) :
    zetaSeries N = (1 - C a * X + C p * X ^ 2) * ((1 - X) * (1 - C p * X))⁻¹ := by
  apply (eq_mul_inv_iff_mul_eq (by simp : constantCoeff ((1 - X) *
    (1 - C p * X) : PowerSeries ℂ) ≠ 0)).mpr
  exact zeta_mul_denominator_of_counts N p a α β hcounts hsum hprod

/-- Conversely, the zeta identity determines every positive point-count coefficient.
No assertion is made about N 0, which never enters the formal logarithm. -/
theorem zeta_eq_rational_iff_counts (N : ℕ → ℂ) (p a α β : ℂ)
    (hsum : α + β = a) (hprod : α * β = p) :
    zetaSeries N = (1 - C a * X + C p * X ^ 2) * ((1 - X) * (1 - C p * X))⁻¹ ↔
      ∀ n : ℕ, 0 < n → N n = p ^ n + 1 - α ^ n - β ^ n := by
  constructor
  · intro hz
    let M : ℕ → ℂ := fun n => p ^ n + 1 - α ^ n - β ^ n
    have hm := zeta_eq_rational_of_counts M p a α β (by intro n hn; rfl) hsum hprod
    have he : formalExp (countLog N) = formalExp (countLog M) := hz.trans hm.symm
    have hl := formalExp_injective (countLog_constant N) (countLog_constant M) he
    intro n hn
    have hc := congrArg (coeff n) hl
    simp only [countLog, coeff_mk] at hc
    have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
    exact (div_left_inj₀ hnC).mp hc
  · intro hcounts
    exact zeta_eq_rational_of_counts N p a α β hcounts hsum hprod

#print axioms zeta_mul_denominator_of_counts
#print axioms zeta_eq_rational_of_counts
#print axioms zeta_eq_rational_iff_counts
end LekcjaModulo.FrobeniusDzeta
