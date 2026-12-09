import LanglandsFirstMainLemma.FiniteField.HasseDavenportLift
import Mathlib.NumberTheory.JacobiSum.Basic
import Mathlib.NumberTheory.LegendreSymbol.Complex

/-!
# Hasse–Davenport dla sum Jacobiego

Most wykorzystuje sprawdzany w tej samej wersji Lean zewnętrzny dowód
Fukuhiro Uedy (epsilon_FML, Apache 2.0). Pochodzenie i adaptacje są zapisane
w `LanglandsFirstMainLemma/provenance.json` i `port.patch`.

Normalizacja znaku jest istotna: −J_lift=(−J)^d dla każdego dodatniego
stopnia rozszerzenia d. Nie ma tutaj założenia o liczbie punktów krzywej.
Wystarczy nietrywialność iloczynu charakterów χφ.
-/

namespace LekcjaModulo.FrobeniusHasseDavenport
open LanglandsFirstMainLemma

variable (k K : Type*) [Field k] [Fintype k] [Field K] [Fintype K] [Algebra k K]

lemma normMulChar_mul (χ φ : MulChar k ℂ) :
    normMulChar k K (χ * φ) = normMulChar k K χ * normMulChar k K φ := by
  ext x
  simp [normMulChar, MulChar.mul_apply]

/-- Ordinary Gauss sums with the sign absorbed into each power. -/
theorem neg_gaussSum_norm (χ : MulChar k ℂ) (ψ : AddChar k ℂ) (hψ : ψ ≠ 1) :
    -gaussSum (normMulChar k K χ) (traceAddChar k K ψ) =
      (-gaussSum χ ψ) ^ Module.finrank k K := by
  simpa only [langlandsGaussSum, normMulChar_inv, inv_inv] using
    (hasseDavenportLift (K := K) χ⁻¹ ψ hψ)

/-- Hasse–Davenport lifting for Jacobi sums, with the parity sign absorbed. -/
theorem neg_jacobiSum_norm (χ φ : MulChar k ℂ) (hχφ : χ * φ ≠ 1) :
    -jacobiSum (normMulChar k K χ) (normMulChar k K φ) =
      (-jacobiSum χ φ) ^ Module.finrank k K := by
  let ψ := AddChar.FiniteField.primitiveChar_to_Complex k
  have hψprim : ψ.IsPrimitive := AddChar.FiniteField.primitiveChar_to_Complex_isPrimitive k
  have hψ : ψ ≠ 1 := by simpa using hψprim (a := 1) one_ne_zero
  have hlift : traceAddChar k K ψ ≠ 1 := (traceAddChar_ne_one_iff k K ψ).mpr hψ
  have hprod : normMulChar k K χ * normMulChar k K φ ≠ 1 := by
    rw [← normMulChar_mul]
    exact (normMulChar_ne_one_iff k K (χ * φ)).mpr hχφ
  have hcardk : (Fintype.card k : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero (α := k)
  have hcardK : (Fintype.card K : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero (α := K)
  rw [jacobiSum_eq_gaussSum_mul_gaussSum_div_gaussSum hcardK hprod
      (AddChar.IsPrimitive.of_ne_one hlift),
    jacobiSum_eq_gaussSum_mul_gaussSum_div_gaussSum hcardk hχφ hψprim,
    ← normMulChar_mul]
  calc
    -(gaussSum (normMulChar k K χ) (traceAddChar k K ψ) *
        gaussSum (normMulChar k K φ) (traceAddChar k K ψ) /
        gaussSum (normMulChar k K (χ * φ)) (traceAddChar k K ψ)) =
      (-gaussSum (normMulChar k K χ) (traceAddChar k K ψ)) *
        (-gaussSum (normMulChar k K φ) (traceAddChar k K ψ)) /
        (-gaussSum (normMulChar k K (χ * φ)) (traceAddChar k K ψ)) := by ring
    _ = (-gaussSum χ ψ) ^ Module.finrank k K *
        (-gaussSum φ ψ) ^ Module.finrank k K /
        (-gaussSum (χ * φ) ψ) ^ Module.finrank k K := by
      rw [neg_gaussSum_norm k K χ ψ hψ, neg_gaussSum_norm k K φ ψ hψ,
        neg_gaussSum_norm k K (χ * φ) ψ hψ]
    _ = ((-gaussSum χ ψ) * (-gaussSum φ ψ) / (-gaussSum (χ * φ) ψ)) ^
        Module.finrank k K := by rw [div_pow, mul_pow]
    _ = (-(gaussSum χ ψ * gaussSum φ ψ / gaussSum (χ * φ) ψ)) ^
        Module.finrank k K := by congr 1; ring

#print axioms neg_jacobiSum_norm
end LekcjaModulo.FrobeniusHasseDavenport
