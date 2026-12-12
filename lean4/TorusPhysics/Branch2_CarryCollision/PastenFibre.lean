import TorusPhysics.Branch2_CarryCollision.PastenLocalGlobalWedge

/-!
Paper 2 supplement to E130. The triple 32 + 49 = 81.
Every locally attainable determinant also has a global realization. Within each
fibre exactly every twentieth local lift extends. Uses the weighted derivative from E130.
-/
set_option autoImplicit false
namespace TorusPhysics.PastenFibre
open LekcjaModulo.LabAbcGRH
open TorusPhysics.Spec

def LocalLift (u v z : ℤ) : Prop :=
  u + v = z ∧ (16 : ℤ) ∣ u ∧ (7 : ℤ) ∣ v ∧ (27 : ℤ) ∣ z

def Leibniz (d : ℕ → ℤ) : Prop :=
  ∀ x y : ℕ, d (x * y) = (x : ℤ) * d y + (y : ℤ) * d x

def Extends (u v z : ℤ) : Prop :=
  u + v = z ∧ ∃ d : ℕ → ℤ, Leibniz d ∧ d 32 = u ∧ d 49 = v ∧ d 81 = z

def W (u v : ℤ) : ℤ := canonicalWedge (32, u) (49, v)

theorem radicals : rad 32 = 2 ∧ rad 49 = 7 ∧ rad 81 = 3 := by
  unfold rad
  rw [show (32 : ℕ) = 2 ^ 5 by norm_num, show (49 : ℕ) = 7 ^ 2 by norm_num,
      show (81 : ℕ) = 3 ^ 4 by norm_num, Nat.primeFactors_prime_pow (by decide) (by decide),
      Nat.primeFactors_prime_pow (by decide) (by decide),
      Nat.primeFactors_prime_pow (by decide) (by decide)]
  simp

theorem on_powers (d : ℕ → ℤ) (h : Leibniz d) :
    d 32 = 80 * d 2 ∧ d 49 = 14 * d 7 ∧ d 81 = 108 * d 3 := by
  have h4 := h 2 2
  have h16 := h 4 4
  have h32 := h 2 16
  have h49 := h 7 7
  have h9 := h 3 3
  have h81 := h 9 9
  norm_num at h4 h16 h32 h49 h9 h81
  refine ⟨by linarith, by linarith, by linarith⟩

theorem extends_iff (u v z : ℤ) :
    Extends u v z ↔ u + v = z ∧ (80 : ℤ) ∣ u ∧ (14 : ℤ) ∣ v ∧ (108 : ℤ) ∣ z := by
  constructor
  · rintro ⟨h, d, hd, rfl, rfl, rfl⟩
    obtain ⟨hu, hv, hz⟩ := on_powers d hd
    exact ⟨h, ⟨_, hu⟩, ⟨_, hv⟩, ⟨_, hz⟩⟩
  · rintro ⟨h, ⟨i, rfl⟩, ⟨j, rfl⟩, ⟨k, rfl⟩⟩
    let t : ℕ → ℤ := fun p => if p = 2 then i else if p = 7 then j else k
    let d := pochodnaPastena t
    have hd : Leibniz d := pochodnaPastena_leibniz t
    have hp (p : ℕ) (hprime : p.Prime) : d p = t p := by
      dsimp [d, pochodnaPastena]
      rw [Nat.Prime.primeFactors hprime]
      rw [Finset.sum_singleton, wspolczynnikPastena, Nat.div_self hprime.pos, hprime.factorization_self]
      simp
    obtain ⟨hu, hv, hz⟩ := on_powers d hd
    rw [hp 2 (by decide)] at hu
    rw [hp 7 (by decide)] at hv
    rw [hp 3 (by decide)] at hz
    exact ⟨h, d, hd, hu, hv, hz⟩

/-- All local realizations of one multiple of the generator. -/
theorem fibre (u v z m : ℤ) :
    LocalLift u v z ∧ W u v = 3024 * m ↔
      ∃ t : ℤ, u = -80*m + 32*t ∧ v = -28*m + 49*t ∧ z = -108*m + 81*t := by
  unfold LocalLift W canonicalWedge
  change (u + v = z ∧ 16 ∣ u ∧ 7 ∣ v ∧ 27 ∣ z) ∧ 32*v - u*49 = 3024*m ↔ _
  constructor
  · rintro ⟨⟨hs, _⟩, hw⟩
    refine ⟨23*(u+80*m) - 15*(v+28*m), ?_, ?_, ?_⟩ <;> linarith
  · rintro ⟨t, rfl, rfl, rfl⟩
    refine ⟨⟨by ring, ⟨-5*m+2*t, by ring⟩, ⟨-4*m+7*t, by ring⟩,
      ⟨-4*m+3*t, by ring⟩⟩, by ring⟩

theorem period (m t : ℤ) :
    Extends (-80*m+32*t) (-28*m+49*t) (-108*m+81*t) ↔ (20 : ℤ) ∣ t := by
  rw [extends_iff]
  constructor
  · rintro ⟨_, ⟨i, hi⟩, _, ⟨k, hk⟩⟩
    refine ⟨2*i - k + m, ?_⟩
    linarith
  · rintro ⟨q, rfl⟩
    exact ⟨by ring, ⟨-m+8*q, by ring⟩, ⟨-2*m+70*q, by ring⟩, ⟨-m+15*q, by ring⟩⟩

theorem images (w : ℤ) :
    ((∃ u v z : ℤ, LocalLift u v z ∧ W u v = w) ↔ (3024 : ℤ) ∣ w) ∧
    ((∃ u v z : ℤ, Extends u v z ∧ W u v = w) ↔ (3024 : ℤ) ∣ w) := by
  obtain ⟨h32,h49,h81⟩ := radicals
  have loc : (∃ u v z : ℤ, LocalLift u v z ∧ W u v = w) ↔ (3024 : ℤ) ∣ w := by
    have h := lokalny_klin_osiagalny_ideal_iff (a:=32) (b:=49) (c:=81)
      (ga:=16) (gb:=7) (gc:=27) (by decide) (by decide)
      (by rw [h32]) (by rw [h49]) (by rw [h81]) w
    simpa [LocalLift, W, and_assoc] using h
  refine ⟨loc, ?_, ?_⟩
  · rintro ⟨u,v,z,he,hw⟩
    rw [extends_iff] at he
    apply loc.mp
    refine ⟨u,v,z,?_,hw⟩
    obtain ⟨hs, ⟨i,hi⟩, ⟨j,hj⟩, ⟨k,hk⟩⟩ := he
    exact ⟨hs, ⟨5*i, by linarith⟩, ⟨2*j, by linarith⟩, ⟨4*k, by linarith⟩⟩
  · rintro ⟨m, rfl⟩
    exact ⟨_,_,_,(period m 0).mpr (dvd_zero _),
      ((fibre _ _ _ m).mpr ⟨0,rfl,rfl,rfl⟩).2⟩

end TorusPhysics.PastenFibre
