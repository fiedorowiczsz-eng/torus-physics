import Statements
import TorusPhysics.Spec
import TorusPhysics.Branch2_CarryCollision.WronskianAndPrimitiveGRH

namespace AudytWave2

/-- Argument ma oryginalny typ z pliku Statements.lean zewnętrznego projektu.
    Twierdzenie ustala zgodność w kierunku potrzebnym do użycia wyniku. -/
theorem zewnetrzny_pas_do_lokalnej_grh (h : PrimitiveDirichletLZerosOnLine) :
    TorusPhysics.Spec.Conjecture_DirichletGRH := by
  intro N _ χ hχ s hz he ho h0 h1
  obtain ⟨hl, hr⟩ :=
    LekcjaModulo.LabAbcGRH.dirichlet_lfunction_nietrywialne_zera_w_pasie χ hχ s hz he ho h0 h1
  exact h N χ hχ s hl hr hz

#print axioms zewnetrzny_pas_do_lokalnej_grh

end AudytWave2
