import LekcjaModulo.GrafPokrycWynikan
import Mathlib.Order.Setoid.Basic

namespace TorusPhysics.QuantumGravity.SkyQubit

open LekcjaModulo.GrafPokrycWynikan

/-- E36 i Xh z E47 używają przeciwnych zwrotów drugiej osi. -/
theorem wspolna_macierz (v : Fin 2 → ℂ) :
    let u := czterowektorFaz (v 0) (v 1)
    LekcjaModulo.JednoLustro.Xh u.1 u.2.1 (-u.2.2.1) u.2.2.2 =
      (2 : ℂ) • Matrix.vecMulVec v (star v) := by
  dsimp only
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [czterowektorFaz, LekcjaModulo.JednoLustro.Xh, Matrix.vecMulVec,
      Complex.normSq_apply, Complex.mul_re, Complex.mul_im] <;> ring

/-- Działanie na spinorze i działanie na macierzy rzędu najwyżej jeden
    tworzą przemienny diagram, również dla nieunitarnego filtru. -/
theorem zgodnosc_dzialania (A : Matrix (Fin 2) (Fin 2) ℂ) (v : Fin 2 → ℂ) :
    A * Matrix.vecMulVec v (star v) * A.conjTranspose =
    Matrix.vecMulVec (A.mulVec v) (star (A.mulVec v)) := by
  rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.vecMul_conjTranspose, star_star]

/-- Iloczyn Minkowskiego wektorów z E36 to dwukrotna norma kwadratowa klina.
    Suma iloczynu składowych czasowych i iloczynu przestrzennego daje licznik
    prawdopodobieństwa przejścia Borna. Obie tożsamości obejmują dowolne spinory. -/
theorem minkowski_i_born (a b c d : ℂ) :
    let u := czterowektorFaz a b
    let v := czterowektorFaz c d
    let przestrzen := u.2.1*v.2.1 + u.2.2.1*v.2.2.1 + u.2.2.2*v.2.2.2
    u.1*v.1 - przestrzen = 2*Complex.normSq (a*d-b*c) ∧
    u.1*v.1 + przestrzen = 2*Complex.normSq (star a*c+star b*d) := by
  dsimp only
  constructor <;>
    simp [czterowektorFaz, Complex.normSq_apply, Complex.mul_re,
      Complex.mul_im] <;> ring

private theorem wspolrzedne (r u v : ℝ) :
    czterowektorFaz (r : ℂ) (⟨u,v⟩ : ℂ) =
      (r^2+u^2+v^2, 2*r*u, -(2*r*v), r^2-(u^2+v^2)) := by
  simp only [czterowektorFaz, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [Complex.normSq_apply, Complex.mul_re, Complex.mul_im, pow_two] <;> ring

/-- Każdy punkt przyszłego stożka pochodzi z mapy E36; wierzchołek też
    jest w obrazie. Dla t=1 otrzymujemy wszystkie kierunki na sferze. -/
theorem obraz_przyszlego_stozka (t x y z : ℝ) (ht : 0 ≤ t)
    (hcone : t^2 = x^2+y^2+z^2) :
    ∃ a b : ℂ, czterowektorFaz a b = (t,x,y,z) := by
  have htz : 0 ≤ t+z := by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg (t+z)]
  by_cases hp : t+z=0
  · have hx : x=0 := by nlinarith [sq_nonneg y, sq_nonneg x, sq_nonneg (t+z), mul_self_nonneg (t-z), congrArg (fun w : ℝ => w*(t-z)) hp]
    have hy : y=0 := by nlinarith [congrArg (fun w : ℝ => w*(t-z)) hp, sq_nonneg y]
    subst x
    subst y
    refine ⟨(0:ℝ), (⟨Real.sqrt t,0⟩ : ℂ), ?_⟩
    rw [wspolrzedne]
    simp [Real.sq_sqrt ht]
    linarith
  · let r := Real.sqrt ((t+z)/2)
    have hpos : 0 < t+z := lt_of_le_of_ne htz (Ne.symm hp)
    have hr : r ≠ 0 := (Real.sqrt_pos.2 (show 0 < (t+z)/2 by linarith)).ne'
    have hr2 : r^2 = (t+z)/2 := Real.sq_sqrt (by linarith)
    let u := x/(2*r)
    let v := -y/(2*r)
    have huv : u^2+v^2 = (t-z)/2 := by
      dsimp [u,v]
      field_simp [hr]
      nlinarith [congrArg (fun w : ℝ => w*(t-z)) hr2]
    refine ⟨(r:ℂ),(⟨u,v⟩:ℂ), ?_⟩
    rw [wspolrzedne]
    simp only [Prod.mk.injEq]
    refine ⟨by linarith, ?_, ?_, by linarith⟩
    · dsimp [u]; field_simp
    · dsimp [v]; field_simp

/-- Włókna mapy E36: dokładnie wspólna faza. Przy zerze sam mnożnik
    fazowy może być dowolny. -/
theorem rowne_dokladnie_do_fazy (a b c d : ℂ) :
    czterowektorFaz a b = czterowektorFaz c d ↔
      ∃ u : ℂ, ‖u‖=1 ∧ c=u*a ∧ d=u*b := by
  constructor
  · intro h
    have ht := congrArg (fun q : ℝ × ℝ × ℝ × ℝ => q.1) h
    have hz := congrArg (fun q : ℝ × ℝ × ℝ × ℝ => q.2.2.2) h
    simp only [czterowektorFaz] at ht hz
    have hac : Complex.normSq a = Complex.normSq c := by linarith
    have hbd : Complex.normSq b = Complex.normSq d := by linarith
    by_cases ha : a=0
    · subst a
      have hc : c=0 := Complex.normSq_eq_zero.mp (by simpa using hac.symm)
      subst c
      by_cases hb : b=0
      · subst b
        have hd : d=0 := Complex.normSq_eq_zero.mp (by simpa using hbd.symm)
        exact ⟨1, by simp, by simp, by simpa using hd⟩
      · refine ⟨d/b, ?_, by simp, by field_simp⟩
        rw [norm_div, Complex.norm_def d, ← hbd, ← Complex.norm_def b]
        exact div_self (norm_ne_zero_iff.mpr hb)
    · have hcone := (przejscie_mat_fiz_fazy_tworza_stozek_swiatla a b 1 (by simp)).2.1
      have hw := (minkowski_i_born a b c d).1
      rw [← h] at hw
      have hzW : a*d-b*c = 0 := Complex.normSq_eq_zero.mp (by nlinarith [hw,hcone])
      refine ⟨c/a, ?_, by field_simp, ?_⟩
      · rw [norm_div, Complex.norm_def c, ← hac, ← Complex.norm_def a]
        exact div_self (norm_ne_zero_iff.mpr ha)
      · field_simp
        linear_combination hzW
  · rintro ⟨u, hu, rfl, rfl⟩
    exact (przejscie_mat_fiz_fazy_tworza_stozek_swiatla a b u hu).2.2.symm

abbrev SpinorJednostkowy := {p : ℂ × ℂ // (czterowektorFaz p.1 p.2).1 = 1}
abbrev Niebo := {n : ℝ × ℝ × ℝ // n.1^2+n.2.1^2+n.2.2^2 = 1}

noncomputable def kierunek (p : SpinorJednostkowy) : Niebo := by
  refine ⟨(czterowektorFaz p.val.1 p.val.2).2, ?_⟩
  have h := (przejscie_mat_fiz_fazy_tworza_stozek_swiatla p.val.1 p.val.2 1 (by simp)).2.1
  rw [p.property] at h
  linarith

theorem kierunek_na : Function.Surjective kierunek := by
  rintro ⟨⟨x,y,z⟩,h⟩
  change x^2+y^2+z^2=1 at h
  obtain ⟨a,b,hab⟩ := obraz_przyszlego_stozka 1 x y z (by norm_num) (by linarith)
  exact ⟨⟨(a,b),congrArg Prod.fst hab⟩,Subtype.ext (congrArg Prod.snd hab)⟩

/-- Relacja użyta w ilorazie poniżej jest dokładnie równoważnością fazową. -/
theorem relacja_ilorazu (p q : SpinorJednostkowy) :
    (Setoid.ker kierunek).r p q ↔
      ∃ u : ℂ, ‖u‖=1 ∧ q.val.1=u*p.val.1 ∧ q.val.2=u*p.val.2 := by
  rw [← rowne_dokladnie_do_fazy]
  change kierunek p = kierunek q ↔ _
  constructor
  · intro h
    exact Prod.ext (p.property.trans q.property.symm) (congrArg Subtype.val h)
  · intro h
    exact Subtype.ext (congrArg Prod.snd h)

/-- Bijekcja czystych stanów kubitu z kierunkami nieba, jako równoważność zbiorów. -/
noncomputable def kubitNiebo : Quotient (Setoid.ker kierunek) ≃ Niebo :=
  Setoid.quotientKerEquivOfSurjective kierunek kierunek_na

/-- Prawdopodobieństwo przejścia między rzeczywistymi promieniami kubitu
    (w zastosowaniach obie pary są niezerowe). -/
noncomputable def przejscie (a b c d : ℝ) : ℝ :=
  (a*c+b*d)^2 / ((a^2+b^2)*(c^2+d^2))

/-- Na promieniach (1,±1) filtr diag(1,1/2) zmienia przejście
    i dla każdego wejścia przepuszcza 5/8 natężenia. -/
theorem filtr_zmienia_przejscie :
    przejscie 1 1 1 (-1) = 0 ∧
    przejscie 1 (1/2) 1 (-(1/2)) = 9/25 ∧
    (1+(1/2:ℝ)^2)/2 = 5/8 ∧
    (1-(1/2:ℝ)^2)/(1+(1/2:ℝ)^2) = 3/5 := by norm_num [przejscie]

#print axioms minkowski_i_born
#print axioms wspolna_macierz
#print axioms zgodnosc_dzialania
#print axioms obraz_przyszlego_stozka
#print axioms rowne_dokladnie_do_fazy
#print axioms relacja_ilorazu
#print axioms kubitNiebo
#print axioms filtr_zmienia_przejscie

end TorusPhysics.QuantumGravity.SkyQubit
