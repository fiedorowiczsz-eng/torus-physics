import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic

/-!
# Co można wywnioskować ze stanu promieniowania?

W modelu dwóch kubitów pierwszy indeks oznacza promieniowanie, drugi wnętrze.
Macierz gęstości stanu czystego ma elementy ψ(a) · conj(ψ(b)). Ślad częściowy
sumuje elementy tej macierzy po wspólnym indeksie wnętrza. Dwa ortogonalne
stany globalne dają w ten sposób ten sam stan promieniowania I/2.

Drugi przykład porównuje przeniesienie kubitu do promieniowania z kanałem
zastępującym wejście stanem I/2. Oba dają dla |+⟩ te same prawdopodobieństwa
w bazie obliczeniowej. I/2 opisuje tu równomierne obsadzenie dwóch poziomów.
Wnioski dotyczą zakresu informacji w pomiarze. Model nie zakłada dynamiki
parowania czarnej dziury ani widma Hawkinga.
-/

namespace TorusPhysics.QuantumGravity.Radiation

noncomputable section

open scoped ComplexConjugate

abbrev Bit := Fin 2
abbrev Qubit := Bit → ℂ
abbrev Joint := (Bit × Bit) → ℂ
abbrev QubitMatrix := Matrix Bit Bit ℂ

/-- Iloczyn skalarny we współrzędnych ortonormalnej bazy. -/
def overlap {ι : Type*} [Fintype ι] (u v : ι → ℂ) : ℂ :=
  ∑ i, conj (u i) * v i

def outer {ι : Type*} (v : ι → ℂ) : Matrix ι ι ℂ :=
  fun i j => v i * conj (v j)

/-- (Tr_wewn ρ)(r,s) = ∑ₖ ρ((r,k),(s,k)), także dla pozadiagonalnych r,s. -/
def traceInterior (ρ : Matrix (Bit × Bit) (Bit × Bit) ℂ) : QubitMatrix :=
  fun r s => ∑ k, ρ (r, k) (s, k)

/-- E(α,β) = α|00⟩ + β|11⟩. -/
def encode (v : Qubit) : Joint :=
  fun p => if p.1 = p.2 then v p.1 else 0

theorem encode_linear (a b : ℂ) (u v : Qubit) :
    encode (a • u + b • v) = a • encode u + b • encode v := by
  funext p
  by_cases h : p.1 = p.2 <;> simp [encode, h]

theorem encode_preserves_overlap (u v : Qubit) :
    overlap (encode u) (encode v) = overlap u v := by
  simp [overlap, Fintype.sum_prod_type, encode]

def decode (w : Joint) : Qubit := fun r => w (r, r)

theorem decode_encode : Function.LeftInverse decode encode := by
  intro v
  funext r
  simp [decode, encode]

theorem encode_decode_on_image {w : Joint} (hw : w ∈ Set.range encode) :
    encode (decode w) = w := by
  obtain ⟨v, rfl⟩ := hw
  rw [decode_encode v]

/-- Cała macierz zredukowana dla dowolnych zespolonych amplitud wejściowych. -/
theorem encoded_radiation (v : Qubit) :
    traceInterior (outer (encode v)) =
      Matrix.diagonal (fun r => ((‖v r‖ ^ 2 : ℝ) : ℂ)) := by
  ext r s
  by_cases h : r = s
  · subst s
    simp [traceInterior, outer, encode, Complex.mul_conj']
  · simp [traceInterior, outer, encode, Matrix.diagonal, h, Ne.symm h]

private def amp : ℂ := ((Real.sqrt (1 / 2) : ℝ) : ℂ)

private theorem amp_weight : amp * conj amp = 1 / 2 := by
  simp only [amp, Complex.conj_ofReal, ← Complex.ofReal_mul]
  rw [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  norm_num

def plus : Qubit := ![amp, amp]
def minus : Qubit := ![amp, -amp]

def mixed : QubitMatrix := (1 / 2 : ℂ) • (1 : QubitMatrix)

theorem plus_minus_orthonormal :
    overlap plus plus = 1 ∧ overlap minus minus = 1 ∧ overlap plus minus = 0 := by
  simp [overlap, Fin.sum_univ_two, plus, minus, mul_comm (conj amp) amp, amp_weight]
  norm_num

theorem encoded_orthogonal : overlap (encode plus) (encode minus) = 0 := by
  rw [encode_preserves_overlap]
  exact plus_minus_orthonormal.2.2

theorem same_full_radiation :
    traceInterior (outer (encode plus)) = mixed ∧
    traceInterior (outer (encode minus)) = mixed := by
  constructor <;> ext r s <;> fin_cases r <;> fin_cases s <;>
    simp [traceInterior, outer, encode, plus, minus, mixed, amp_weight]

/-- Nawet znając całą lokalną macierz, nie da się odzyskać obu wejść. -/
theorem no_radiation_decoder :
    ¬ ∃ D : QubitMatrix → Qubit, D (traceInterior (outer (encode plus))) = plus ∧
      D (traceInterior (outer (encode minus))) = minus := by
  rintro ⟨D, hp, hm⟩
  rw [same_full_radiation.1] at hp
  rw [same_full_radiation.2] at hm
  have heq : plus = minus := hp.symm.trans hm
  have h := plus_minus_orthonormal.2.2
  rw [← heq, plus_minus_orthonormal.1] at h
  exact one_ne_zero h

/-! ## Końcowe przeniesienie kubitu i kanał kasujący -/

/-- F(v) = v ⊗ |0⟩. Wnętrze kończy w tym samym stanie dla każdego wejścia. -/
def transfer (v : Qubit) : Joint := fun p => if p.2 = 0 then v p.1 else 0

theorem transfer_linear (a b : ℂ) (u v : Qubit) :
    transfer (a • u + b • v) = a • transfer u + b • transfer v := by
  funext p
  by_cases h : p.2 = 0 <;> simp [transfer, h]

theorem transfer_preserves_overlap (u v : Qubit) :
    overlap (transfer u) (transfer v) = overlap u v := by
  simp [overlap, Fintype.sum_prod_type, transfer]

theorem transfer_radiation (v : Qubit) :
    traceInterior (outer (transfer v)) = outer v := by
  ext r s
  simp [traceInterior, outer, transfer]

/-- Po zsumowaniu po promieniowaniu znormalizowane wejście zostawia wnętrze
    w stanie |0⟩⟨0|, niezależnie od amplitud wejściowych. -/
theorem transfer_fixed_interior (v : Qubit) (h : (outer v).trace = 1) :
    (fun i j : Bit => ∑ r : Bit, outer (transfer v) (r, i) (r, j)) =
      outer (![1, 0] : Qubit) := by
  change ∑ r, v r * conj (v r) = 1 at h
  funext i j
  fin_cases i <;> fin_cases j <;> simp [outer, transfer, h]

/-- Liniowy kanał zastępujący wejściową macierz o śladzie jeden stanem I/2. -/
def erase (ρ : QubitMatrix) : QubitMatrix := ρ.trace • mixed

theorem erase_normalized {ρ : QubitMatrix} (h : ρ.trace = 1) : erase ρ = mixed := by
  simp [erase, h]

/-- Kanały zgadzają się co do obu prawdopodobieństw Borna dla |+⟩, choć
    pełne macierze promieniowania różnią się elementem (0,1). -/
theorem transfer_erase_single_input :
    (∀ r, traceInterior (outer (transfer plus)) r r = (1 / 2 : ℂ) ∧
      erase (outer plus) r r = (1 / 2 : ℂ)) ∧
    traceInterior (outer (transfer plus)) ≠ erase (outer plus) := by
  have htr : (outer plus).trace = 1 := by
    norm_num [Matrix.trace, Matrix.diag, Fin.sum_univ_two, outer, plus, amp_weight]
  rw [transfer_radiation, erase_normalized htr]
  constructor
  · intro r
    fin_cases r <;> simp [outer, plus, mixed, amp_weight]
  · intro h
    have h01 := congrArg (fun ρ : QubitMatrix => ρ 0 1) h
    norm_num [outer, plus, mixed, Matrix.one_apply, amp_weight] at h01

end
end TorusPhysics.QuantumGravity.Radiation
