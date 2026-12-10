import TorusPhysics.QuantumGravity.TwoMassPhase

/-!
# Czteropulsowy protokół z mediatorem dwupoziomowym

Każda masa steruje jedną operacją na mediatorze przez wybór ramienia.
Kolejność czasowa to X, Z, X, Z. Liczymy amplitudy całego układu
w bazie dróg obu mas i w bazie obliczeniowej mediatora.

Twierdzenie o komutujących inwolucjach dotyczy tej samej sekwencji impulsów.
Realizacja tych sprzężeń przez pole grawitacyjne wymaga osobnego modelu dynamiki.
-/

namespace TorusPhysics.QuantumGravity

noncomputable section

abbrev MediatorKet := Fin 2 → ℂ
abbrev MassMediatorKet := Arm → Arm → MediatorKet

/-- Sterowanie przez ramię 1, przy zachowaniu obu indeksów dróg. -/
def armControlled {α : Type*} (gate : α → α) (arm : Arm) (v : α) : α :=
  if arm = 1 then gate v else v

/-- Pierwsza masa steruje impulsami 1 i 3, druga impulsami 2 i 4. -/
def fourPulses {α : Type*} (x z : α → α) (i j : Arm) (v : α) : α :=
  armControlled z j (armControlled x i (armControlled z j (armControlled x i v)))

def mediatorX (v : MediatorKet) : MediatorKet := ![v 1, v 0]

def mediatorZ (v : MediatorKet) : MediatorKet := ![v 0, -(v 1)]

def czSign (i j : Arm) : ℂ := if i = 1 ∧ j = 1 then -1 else 1

/-- Dla każdego wektora mediatora pełna pętla daje znak CZ razy ten wektor. -/
theorem fourPulses_pauli (i j : Arm) (v : MediatorKet) :
    fourPulses mediatorX mediatorZ i j v = fun k => czSign i j * v k := by
  funext k
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    norm_num [fourPulses, armControlled, mediatorX, mediatorZ, czSign]

/-- Działanie protokołu na wspólnych amplitudach, także dla wejścia skorelowanego. -/
def mediatorEvolution (ψ : MassMediatorKet) : MassMediatorKet :=
  fun i j => fourPulses mediatorX mediatorZ i j (ψ i j)

theorem mediatorEvolution_eq_cz (ψ : MassMediatorKet) :
    mediatorEvolution ψ = fun i j k => czSign i j * ψ i j k := by
  funext i j
  exact fourPulses_pauli i j (ψ i j)

def massMediatorProduct (A : Amplitudes) (v : MediatorKet) : MassMediatorKet :=
  fun i j k => A i j * v k

def czOnMasses (A : Amplitudes) : Amplitudes :=
  fun i j => czSign i j * A i j

/-- Dla początkowo niezależnego mediatora stan końcowy rozkłada się na
    masy po bramce CZ oraz dokładnie ten sam wektor mediatora. -/
theorem mediatorEvolution_product (A : Amplitudes) (v : MediatorKet) :
    mediatorEvolution (massMediatorProduct A v) = massMediatorProduct (czOnMasses A) v := by
  rw [mediatorEvolution_eq_cz]
  funext i j k
  exact (mul_assoc _ _ _).symm

/-- Wyjście dla |++⟩ ma fazę π na ramieniu 11. -/
theorem czOnMasses_plusPlus :
    czOnMasses (fun _ _ => 1 / 2) = phaseState !![0, 0; 0, Real.pi] := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [czOnMasses, czSign, phaseState_apply, Complex.exp_pi_mul_I]

/-- Po czterech impulsach mediator odłącza się, a czysty stan mas jest splątany. -/
theorem mediator_entangles_plusPlus (v : MediatorKet) :
    mediatorEvolution (massMediatorProduct (fun _ _ => 1 / 2) v) =
        massMediatorProduct (czOnMasses (fun _ _ => 1 / 2)) v ∧
      ¬ IsProductAmplitude (czOnMasses (fun _ _ => 1 / 2)) := by
  refine ⟨mediatorEvolution_product _ _, ?_⟩
  rw [czOnMasses_plusPlus]
  exact controlled_pi_entangled

/-- Próba kontrolna dla tego protokołu. Dwie komutujące inwolucje
    dają identyczność w każdej z czterech gałęzi. -/
theorem fourPulses_commuting_involutions {α : Type*} (x z : α → α)
    (hx : Function.Involutive x) (hz : Function.Involutive z)
    (hxz : Function.Commute x z) (i j : Arm) (v : α) :
    fourPulses x z i j v = v := by
  fin_cases i <;> fin_cases j <;> simp [fourPulses, armControlled, hxz.eq, hx v, hz v]

end
end TorusPhysics.QuantumGravity
