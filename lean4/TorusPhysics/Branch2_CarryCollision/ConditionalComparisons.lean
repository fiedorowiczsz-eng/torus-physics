import TorusPhysics.Main

/-!
Comparison based on torus-physics 88cea458 (Lean 4.37.0-rc1).
The premise below is the shape of explicit_abc_bound, with the function cutoff
left as a parameter. It remains a hypothesis throughout. No external proof is imported.
Source: openai/math 0a7d702b, lean/OAI/NumberTheory/ABC/Effective/Main.lean.
-/
set_option autoImplicit false
namespace TorusPhysics.AbcBridge
open TorusPhysics.Spec TorusPhysics.CompactionCore
open LekcjaModulo

def Conjecture_SourceBound (cutoff : ℝ → ℕ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
    (c : ℝ) ≤ (cutoff δ : ℝ) * (((a * b * c).primeFactors.prod id : ℕ) : ℝ) ^ (1 + δ)

theorem same_radical (n : ℕ) : n.primeFactors.prod id = rad n := rfl

/-- Turn the weak real inequality into the strict natural inequality, including
the off-by-one in the multiplier. -/
theorem effective {cutoff : ℝ → ℕ} (H : Conjecture_SourceBound cutoff)
    (p q : ℕ) (hq : 0 < q) (hp : q < p) :
    EffectiveAbc p q (cutoff ((p : ℝ) / q - 1) + 1) := by
  intro a b c ha hb hab hc
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hpr : (q : ℝ) < p := by exact_mod_cast hp
  let δ : ℝ := (p : ℝ) / q - 1
  have hδ : 0 < δ := sub_pos.mpr ((one_lt_div hqr).mpr hpr)
  let R := rad (a * b * c)
  have hr : 0 < R := LabAbcGRH.radykal_pos _
  have hr' : (0 : ℝ) < R := by exact_mod_cast hr
  have hs : (c : ℝ) ≤ (cutoff δ : ℝ) * (R : ℝ) ^ (1 + δ) := H δ hδ a b c ha hb hab hc
  have hlt : (c : ℝ) < ((cutoff δ : ℝ) + 1) * (R : ℝ) ^ (1 + δ) :=
    hs.trans_lt (mul_lt_mul_of_pos_right (lt_add_one _) (Real.rpow_pos_of_pos hr' _))
  have he : (1 + δ) * (q : ℝ) = (p : ℝ) := by
    dsimp [δ]
    field_simp
    ring
  have hpow : ((R : ℝ) ^ (1 + δ)) ^ q = (R : ℝ) ^ p := by
    rw [← Real.rpow_mul_natCast hr'.le, he, Real.rpow_natCast]
  have h := pow_lt_pow_left₀ hlt (by positivity) hq.ne'
  rw [mul_pow, hpow] at h
  change c ^ q < (cutoff δ + 1) ^ q * R ^ p
  exact_mod_cast h

theorem local_wedge {cutoff : ℝ → ℕ} (H : Conjecture_SourceBound cutoff)
    (p q : ℕ) (hq : 0 < q) (hp : q < p) :
    ArithmeticWedgePostulate p q (cutoff ((p : ℝ) / q - 1) + 1) :=
  (arithmetic_wedge_iff_effective_abc p q _ hq).mpr (effective H p q hq hp)

theorem modified_frey {cutoff : ℝ → ℕ} (H : Conjecture_SourceBound cutoff)
    (p q : ℕ) (hq : 0 < q) (hp : q < p) :
    ModifiedFreySzpiro p q (4096 * (cutoff ((p : ℝ) / q - 1) + 1) ^ 6) :=
  TorusPhysics.Main.main_goal_12_modified_frey_szpiro_iff_abc.2.2.2
    p q _ hq (effective H p q hq hp)

theorem non_wieferich {cutoff : ℝ → ℕ} (H : Conjecture_SourceBound cutoff) :
    Set.Infinite {p : ℕ | p.Prime ∧ ¬ p ^ 2 ∣ 2 ^ (p - 1) - 1} :=
  SkolemDomino.krawedz_abc_nieskonczony_zbior_nie_wiefericha
    (effective H 6 5 (by decide) (by decide))

/-- E108 expressed literally, with no geometric data added. -/
def HeightWitness (p q K : ℕ) : Prop :=
  ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
    ∃ l₁ l₂ w d : ℝ, l₂ = 13 * l₁ - d ∧ 12 * l₁ = w + d ∧
      (q : ℝ) * Real.log c ≤ w ∧
      l₂ - l₁ < (q : ℝ) * Real.log K + (p : ℝ) * Real.log (rad (a * b * c))

/-- The bare scalar conditions of E108 are equivalent to the target.
This does not construct any geometric Arakelov data. -/
theorem height_iff (p q K : ℕ) (hK : 0 < K) :
    HeightWitness p q K ↔ EffectiveAbc p q K := by
  constructor
  · exact fun H => LabAbcGRH.mumford_noether_parshin_most_do_abc hK H
  intro H a b c ha hb hab hc
  have hc' : 0 < c := by omega
  have hr : 0 < rad (a * b * c) := LabAbcGRH.radykal_pos _
  have hx : (c : ℝ) ^ q < (K : ℝ) ^ q * (rad (a * b * c) : ℝ) ^ p := by
    exact_mod_cast H a b c ha hb hab hc
  have hlo := Real.log_lt_log (by positivity) hx
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow] at hlo
  let w := (q : ℝ) * Real.log c
  refine ⟨w/12, 13*(w/12), w, 0, by ring, by ring, le_rfl, ?_⟩
  rw [show 13*(w/12)-w/12 = w by ring]
  exact hlo

open scoped Classical
/-- Trivial-zero convention of OAI.NumberTheory.GRH, FormalConjectures.lean. -/
noncomputable def trivialZeros {q : ℕ} (χ : DirichletCharacter ℂ q) : Set ℤ :=
  if q = 1 then {-2 * (n + 1) | (n : ℕ)} else
    if χ.Odd then {-2 * n - 1 | (n : ℕ)} else {-2 * n | (n : ℕ)}

def Conjecture_SourceGRH : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
    ∀ s : ℂ, χ.LFunction s = 0 → s ∉ Int.cast '' trivialZeros χ → s.re = 1 / 2

theorem primitive_grh (H : Conjecture_SourceGRH) : DirichletGRH := by
  intro q hq χ hp s hs hneg he ho _
  apply H q χ hp s hs
  rintro ⟨z, hz, rfl⟩
  unfold trivialZeros at hz
  split_ifs at hz with h1 _hodd
  · obtain ⟨n, rfl⟩ := hz
    exact hneg ⟨n, by push_cast; rfl⟩
  · obtain ⟨n, rfl⟩ := hz
    exact he h1 ⟨n, by push_cast; rfl⟩
  · obtain ⟨n, rfl⟩ := hz
    cases n with
    | zero => exact ho h1 (by simp)
    | succ k => exact hneg ⟨k, by push_cast; rfl⟩

theorem ordinary_rh (H : Conjecture_SourceGRH) : RiemannHypothesis :=
  TorusPhysics.Main.main_goal_14_grh_implies_mathlib_rh (primitive_grh H)

/- The two formulations of the image use the same set of determinants.
This proof uses only TorusPhysics. It works for all positive primitive triples. -/
open LabAbcGRH in
theorem weighted_image {a b c : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hs : a + b = c) (hc : Nat.Coprime a b) (w : ℤ) :
    (generatorGlobalnegoKlinaPastena a b c : ℤ) ∣ w ↔
      ∃ t : ℕ → ℤ, pochodnaPastena t a + pochodnaPastena t b = pochodnaPastena t c ∧
        (a : ℤ) * pochodnaPastena t b - (b : ℤ) * pochodnaPastena t a = w := by
  rw [← globalny_klin_leibniza_ideal_iff ha hb hs hc w]
  constructor
  · rintro ⟨d, hl, h, hw⟩
    refine ⟨d, ?_, ?_⟩
    · rw [kazda_pochodna_leibniza_eq_pasten d hl ha.ne',
        kazda_pochodna_leibniza_eq_pasten d hl hb.ne',
        kazda_pochodna_leibniza_eq_pasten d hl (show c ≠ 0 by omega)] at h
      exact h
    · simp only [canonicalWedge] at hw
      rw [kazda_pochodna_leibniza_eq_pasten d hl ha.ne',
        kazda_pochodna_leibniza_eq_pasten d hl hb.ne'] at hw
      rw [mul_comm (b : ℤ)]
      exact hw
  · rintro ⟨t, h, hw⟩
    refine ⟨pochodnaPastena t, pochodnaPastena_leibniz t, h, ?_⟩
    rw [mul_comm (b : ℤ)] at hw
    exact hw

/-- All the exponents currently used by the outgoing abc edges. -/
noncomputable def K (f : ℝ → ℕ) (p q : ℕ) : ℕ := f ((p : ℝ) / q - 1) + 1

section
variable {f : ℝ → ℕ}

theorem from_bound_E25 (h : Conjecture_SourceBound f) {x y z n : ℕ} (hx : 0 < x) (hy : 0 < y)
    (hz : 2 ≤ z) (hn : 4 ≤ n) (hc : Nat.Coprime x y) (hs : x ^ n + y ^ n = z ^ n) :
    z ^ (6 * n - 21) < K f 7 6 ^ 6 ∧ z ^ 3 < K f 7 6 ^ 6 :=
  GrafPokrycWynikan.krawedz_abc_do_fermata (effective h 7 6 (by decide) (by decide)) hx hy hz hn hc hs

theorem from_bound_E26 (h : Conjecture_SourceBound f) {x y c m n : ℕ} (hx : 0 < x) (hy : 0 < y)
    (hc : 0 < c) (hm : 3 ≤ m) (hn : 3 ≤ n) (hcop : Nat.Coprime (y ^ n) c)
    (hs : y ^ n + c = x ^ m) : x ^ m < K f 6 5 ^ 5 * c ^ 6 ∧ y ^ n < K f 6 5 ^ 5 * c ^ 6 :=
  GrafPokrycWynikan.krawedz_abc_do_pillai_catalana
    (effective h 6 5 (by decide) (by decide)) hx hy hc hm hn hcop hs

theorem from_bound_E27 (h : Conjecture_SourceBound f) {x y d : ℕ} (hx : 0 < x) (hy : 0 < y) (hd : 0 < d) :
    (Nat.Coprime (y ^ 3) d → y ^ 3 + d = x ^ 2 → x < K f 10 9 ^ 9 * d ^ 10) ∧
    (Nat.Coprime (x ^ 2) d → x ^ 2 + d = y ^ 3 → y ^ 2 < K f 10 9 ^ 9 * d ^ 10) :=
  GrafPokrycWynikan.krawedz_abc_do_halla (effective h 10 9 (by decide) (by decide)) hx hy hd

theorem from_bound_E74 (h : Conjecture_SourceBound f) {a b x y D n : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hx : 0 < x) (hy : 0 < y) (hD : 0 < D) (hle : y ≤ a * x)
    (hc : Nat.Coprime (b * y ^ n) D) (hs : b * y ^ n + D = a * x ^ n) :
    (a * x ^ n) ^ 6 < K f 7 6 ^ 6 * (a * b) ^ 7 * a ^ 7 * x ^ 14 * D ^ 7 :=
  SkolemDomino.krawedz_abc_do_rotha_potegowego
    (effective h 7 6 (by decide) (by decide)) ha hb hx hy hD hle hc hs

theorem from_bound_E88 (h : Conjecture_SourceBound f) (x c z m n : ℕ) (hx : 1 ≤ x) (hc : 1 ≤ c)
    (hz : 2 ≤ z) (hm : 2 ≤ m) (hn : 3 ≤ n) (hcop : Nat.Coprime (x ^ m) c)
    (hs : x ^ m + c = z ^ n) :
    (z ^ n) ^ 5 < K f 11 10 ^ 60 * c ^ 66 ∧ (x ^ m) ^ 5 < K f 11 10 ^ 60 * c ^ 66 :=
  MilenijneMosty.krawedz_abc_tijdeman_catalan
    (effective h 11 10 (by decide) (by decide)) x c z m n hx hc hz hm hn hcop hs

theorem from_bound_E109 (h : Conjecture_SourceBound f) {x y z n : ℕ} (hx : 0 < x) (hy : 0 < y)
    (hz : 2 ≤ z) (hn : 7 ≤ n) (hc : Nat.Coprime x y) (hs : x ^ n + y ^ n = z ^ n) :
    z ^ (n - 6) < K f 2 1 ∧ 2 ≤ K f 2 1 :=
  LabAbcGRH.krawedz_abc_wykladnik2_do_fermata_n7
    (effective h 2 1 (by decide) (by decide)) hx hy hz hn hc hs
end

/-- Abstract reduction for the permanent. Both the lower bound and the polynomial
cost of compiling affine determinants remain explicit hypotheses. -/
theorem projection_gap (cost : ℕ → ℕ)
    (lower : ∀ C : ℕ, ∃ N, ∀ n ≥ N, n ^ C < cost n)
    (compile : ∀ d : ℕ, ∃ C N : ℕ, ∀ n ≥ N, ∀ m : ℕ, m ≤ n ^ d + d →
      ∀ (L₀ : Matrix (Fin m) (Fin m) ℚ) (L : Fin n → Fin n → Matrix (Fin m) (Fin m) ℚ),
      (∀ A : Matrix (Fin n) (Fin n) ℚ,
        A.permanent = (L₀ + ∑ i : Fin n, ∑ j : Fin n, A i j • L i j).det) → cost n ≤ n ^ C) :
    Conjecture_ValiantPermanentProjectionGap := by
  intro d
  obtain ⟨C,N,hC⟩ := compile d
  obtain ⟨M,hM⟩ := lower C
  refine ⟨N + M + 1, by omega, ?_⟩
  rintro m hm ⟨A,B,h⟩
  exact (not_lt_of_ge (hC _ (by omega) m hm A B h)) (hM _ (by omega))

end TorusPhysics.AbcBridge
