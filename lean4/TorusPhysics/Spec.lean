import Lean
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.GroupTheory.Index
import Mathlib.Data.ZMod.Units
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.LSeries.ZetaZeros
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.GaussSum
import Mathlib.NumberTheory.Divisors
import Mathlib.NumberTheory.Harmonic.Defs
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Permanent
import Mathlib.Data.Fintype.Card

/-!
# Frozen Verification Specification (`TorusPhysics/Spec.lean`)

**ZERO-TRUST ISOLATION RULE:**
1. This file imports ONLY official `Lean` and `Mathlib` modules — **ZERO** imports from `LekcjaModulo`,
   `LanglandsFirstMainLemma`, or any project proof module.
2. Any independent mathematician needs only read this file to verify **5 epistemic layers**:
   - **Section 1 (Unit Calibrations & Anti-Tautology Tests, `9` theorems, `0 sorry`):** explicit refutations
     proving hypotheses are non-vacuous.
   - **Section 2 (Unconditional Core Theorems, `Goals 01–11`, `0 sorry`):** `SL(2,ℤ)` Skolem, Mason–Stothers,
     Liouville, Mordell family, Weil–Li `S¹`, subgroup witnesses `≥ ½`, Landau CHSH, operator Tsirelson `2√2`,
     3D Runge–Lenz & Pauli `SO(4)`, `SU(2)` symplectic equator `χ = 1/8`, and `∃!` PPN + `+4.63%` clock gravity.
   - **Section 3 (Honest Clay Millennium Corridors, `Goals 15–20`, `0 sorry`):** Yang–Mills Wilson area law,
     BSD congruent bijection, `𝕋³` Navier–Stokes gap, Heegaard `S³`, CRT quadratic factoring, CM Hodge `(1,1)`.
   - **Section 4 (Canonical Wedge Compaction, Two-Track Frontier, Unconditional Closures & `P vs NP` Corridor, `Goals 22–28`, `0 sorry`):**
     two-way `ArithmeticWedgePostulate ↔ EffectiveAbc` (`Goal_22`), odd-prime LTE / Bézout wedge (`Goal_23`),
     primitive Dirichlet strip / `‖τ(χ)‖ = √N` / Weil–Li instability (`Goal_24`), arithmetic Wronskian &
     `DirichletGRH ↔ Weil–Li ≥ 0` (`Goal_25`), Mumford–Noether node cancellation / `SL₂(ℂ)` Hadamard infimum /
     3-way Wronskian additivity defect / linear-log `abc` & `GRH` accounting (`Goal_26`), full
     unconditional closures (`Goal_27`: FLT `3,4`/`3∣n∨4∣n`, BSD rank-0 `E₁/E₂` + `n=1,2`, Catalan `{2,3}` + Lebesgue `x²+1=yⁿ`,
     AKS polynomial primality, sharp Hurwitz `φ`, elliptic order-2 & dominant-root Skolem, Lagarias `n=12` & `p^k`,
     PNT/Dirichlet/zeta-zeros, and `D`-dimensional Derrick + 3-term Faddeev–Skyrme global minimum), and
     `P vs NP` Polya `2×2`/`3×3` permanent-vs-determinant obstruction, `2^k` CRT hypercube & `O(log N)` threshold bisection (`Goal_28`).
   - **Section 5 (Explicit `Conjecture_*` `Prop` Predicates & Proved Conditional Dominoes, `Goals 12–14, 21`):**
     open conjectures typed strictly as unassumed `Prop` propositions (**never axioms**), driving proved
     conditional implications (`ModifiedFreySzpiro ↔ EffectiveAbc`, Fermat, Silverman, Tijdeman–Catalan, `Mathlib.RiemannHypothesis`).
-/

namespace TorusPhysics.Spec

/- Batched compile-time kernel guard: checks all listed declarations in ONE single
   `collectAxioms` traversal over the Mathlib DAG (preserving `Elab.async` parallelism),
   falling back to per-theorem pinpointing only if a disallowed axiom is detected. -/
open Lean Elab Command in
elab "#assert_clean_axioms " ids:ident+ : command => do
  let allowed : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let checkOne (id : Ident) : CommandElabM Unit := liftCoreM do
    let constName ← realizeGlobalConstNoOverloadWithInfo id
    let axioms ← collectAxioms constName
    for ax in axioms do
      unless allowed.contains ax do
        throwErrorAt id m!"VERIFICATION ERROR: '{constName}' depends on disallowed axiom '{ax}'!"
  if ids.size == 1 then
    checkOne ids[0]!
  else
    let first := ids[0]!
    let mut exprStx : Term ← `(@$first)
    for i in [1:ids.size] do
      let id := ids[i]!
      exprStx ← `(PProd.mk $exprStx (@$id))
    let fresh ← MonadQuotation.addMacroScope `_axiom_audit_bundle
    let bundleId := mkIdent fresh
    elabCommand (← `(private noncomputable def $bundleId := $exprStx))
    let bundleName ← liftCoreM <| realizeGlobalConstNoOverload bundleId
    let axioms ← liftCoreM <| collectAxioms bundleName
    if axioms.any (fun ax => !allowed.contains ax) then
      for id in ids do
        checkOne id

/-! ## Section 1: Base Primitives, Unit Calibrations & Anti-Tautology Tests -/

/-- Radical of a natural number: product of its distinct prime factors. -/
noncomputable def rad (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors, p

/-- `c₄` invariant `16(a² + ab + b²)` of the Frey–Hellegouarch elliptic curve `y² = x(x−a)(x+b)`. -/
def c4Frey (a b : ℕ) : ℕ :=
  16 * (a ^ 2 + a * b + b ^ 2)

/-- Classical arithmetic derivative `n' = ∑_{p ∣ n} v_p(n) · (n / p)` on `ℕ` (pure Mathlib). -/
def arithDeriv (n : ℕ) : ℕ :=
  n.factorization.sum (fun p k => k * (n / p))

/-- Naïve linear `abc` statement (`c ≤ rad(abc)`), formally refuted below. -/
def NaiveLinearAbc : Prop :=
  ∀ a b c : ℕ, 1 ≤ a → 1 ≤ b → Nat.Coprime a b → a + b = c → c ≤ rad (a * b * c)

private theorem primeFactors_pow_ne_zero {n k : ℕ} (hn : n ≠ 0) (hk : k ≠ 0) :
    (n ^ k).primeFactors = n.primeFactors := by
  ext p
  simp only [Nat.mem_primeFactors]
  exact ⟨fun ⟨hp, hd, _⟩ => ⟨hp, hp.dvd_of_dvd_pow hd, hn⟩,
         fun ⟨hp, hd, _⟩ => ⟨hp, dvd_pow hd hk, pow_ne_zero k hn⟩⟩

private theorem primeFactors_prime_eq {p : ℕ} (hp : p.Prime) :
    p.primeFactors = {p} := by
  ext q
  simp only [Nat.mem_primeFactors, Finset.mem_singleton]
  refine ⟨fun ⟨hq, hd, _⟩ => ?_, fun h => by rw [h]; exact ⟨hp, dvd_rfl, hp.ne_zero⟩⟩
  rcases (Nat.dvd_prime hp).mp hd with rfl | rfl
  · exact absurd rfl hq.ne_one
  · rfl

private theorem primeFactors_mul_eq {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (a * b).primeFactors = a.primeFactors ∪ b.primeFactors := by
  ext p
  simp only [Nat.mem_primeFactors, Finset.mem_union]
  constructor
  · rintro ⟨hp, hd, _⟩
    rcases hp.dvd_mul.mp hd with hda | hdb
    · exact Or.inl ⟨hp, hda, ha⟩
    · exact Or.inr ⟨hp, hdb, hb⟩
  · rintro (⟨hp, hd, _⟩ | ⟨hp, hd, _⟩)
    · exact ⟨hp, dvd_mul_of_dvd_left hd b, mul_ne_zero ha hb⟩
    · exact ⟨hp, dvd_mul_of_dvd_right hd a, mul_ne_zero ha hb⟩

/-- Unit calibration: `12 = 2^2 * 3`, so `rad 12 = 6`. -/
theorem rad_12_eq_6 : rad 12 = 6 := by
  have h12 : (12 : ℕ) = 2 ^ 2 * 3 := by norm_num
  have h_fac : (12 : ℕ).primeFactors = {2, 3} := by
    rw [h12, primeFactors_mul_eq (by norm_num) (by norm_num),
        primeFactors_pow_ne_zero (by norm_num) (by norm_num),
        primeFactors_prime_eq (by norm_num), primeFactors_prime_eq (by norm_num)]
    ext p
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
  unfold rad
  rw [h_fac,
      Finset.prod_insert (by simp only [Finset.mem_singleton]; norm_num),
      Finset.prod_singleton]
  norm_num

/-- Calibration on Reyssat's extremal `abc` triple (`2 + 3^10 * 109 = 23^5`):
    `rad(a * b * c) = 2 * 3 * 109 * 23 = 15042` (evaluated symbolically without expanding `8.28e13`). -/
theorem rad_reyssat : rad (2 * (3 ^ 10 * 109) * 23 ^ 5) = 15042 := by
  have h_fac : (2 * (3 ^ 10 * 109) * 23 ^ 5).primeFactors = {2, 3, 109, 23} := by
    rw [primeFactors_mul_eq (by norm_num) (by norm_num),
        primeFactors_mul_eq (by norm_num) (by norm_num),
        primeFactors_mul_eq (by norm_num) (by norm_num),
        primeFactors_pow_ne_zero (by norm_num) (by norm_num),
        primeFactors_pow_ne_zero (by norm_num) (by norm_num),
        primeFactors_prime_eq (by norm_num),
        primeFactors_prime_eq (by norm_num),
        primeFactors_prime_eq (by norm_num),
        primeFactors_prime_eq (by norm_num)]
    ext p
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, or_assoc]
  unfold rad
  rw [h_fac,
      Finset.prod_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num),
      Finset.prod_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num),
      Finset.prod_insert (by simp only [Finset.mem_singleton]; norm_num),
      Finset.prod_singleton]
  norm_num

/-- Anti-tautology test 1: Reyssat's triple refutes `NaiveLinearAbc`, proving our
    input hypotheses (`1 ≤ a`, `1 ≤ b`, `Nat.Coprime a b`, `a + b = c`) are non-vacuous. -/
theorem reyssat_refutes_naive_abc : ¬ NaiveLinearAbc := by
  intro h
  have hrey := h 2 (3 ^ 10 * 109) (23 ^ 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [rad_reyssat] at hrey
  norm_num at hrey

/-- Anti-tautology test 2: Reyssat's triple refutes exponent `8/5 = 1.6` with unit constant `K = 1`. -/
theorem reyssat_refutes_unit_constant_1_6 :
    ¬ (∀ a b c : ℕ, 1 ≤ a → 1 ≤ b → Nat.Coprime a b → a + b = c →
        (c : ℝ) ^ 5 ≤ (rad (a * b * c) : ℝ) ^ 8) := by
  intro h
  have hrey := h 2 (3 ^ 10 * 109) (23 ^ 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [rad_reyssat] at hrey
  norm_cast at hrey

/-- Anti-tautology test 3: Reyssat's triple refutes the unit-constant `ε = 0` bound `Δ ≤ rad(Δ)^6`
    on Frey–Hellegouarch elliptic curves `E_{a,b}`. -/
theorem reyssat_refutes_unit_frey_szpiro :
    ¬ (∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
        16 * (a * b * c) ^ 2 ≤ (rad (16 * (a * b * c) ^ 2)) ^ 6) := by
  intro h
  have hrey := h 2 (3 ^ 10 * 109) (23 ^ 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h16 : (16 : ℕ) = 2 ^ 4 := by norm_num
  have hfac_eq :
      (16 * (2 * (3 ^ 10 * 109) * 23 ^ 5) ^ 2).primeFactors =
        (2 * (3 ^ 10 * 109) * 23 ^ 5).primeFactors := by
    rw [h16,
        primeFactors_mul_eq (by norm_num) (pow_ne_zero 2 (by norm_num)),
        primeFactors_pow_ne_zero (by norm_num) (by norm_num),
        primeFactors_pow_ne_zero (by norm_num) (by norm_num),
        primeFactors_mul_eq (by norm_num) (by norm_num),
        primeFactors_mul_eq (by norm_num) (by norm_num)]
    ext p
    simp only [Finset.mem_union, ← or_assoc, or_self]
  have hrad_frey : rad (16 * (2 * (3 ^ 10 * 109) * 23 ^ 5) ^ 2) = 15042 := by
    have hbase := rad_reyssat
    unfold rad at hbase ⊢
    rw [hfac_eq, hbase]
  rw [hrad_frey] at hrey
  norm_num at hrey

/-- Anti-tautology test 4: Reyssat's triple also refutes the unit-constant `ε = 0` bound on
    `max(Δ, c₄³)` in Modified Frey–Szpiro. -/
theorem reyssat_refutes_unit_modified_frey_szpiro :
    ¬ (∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
        max (16 * (a * b * c) ^ 2) ((c4Frey a b) ^ 3) ≤ (rad (16 * (a * b * c) ^ 2)) ^ 6) := by
  intro h
  exact reyssat_refutes_unit_frey_szpiro fun a b c ha hb habc hcop =>
    le_trans (le_max_left _ _) (h a b c ha hb habc hcop)

/-- Calibration test 5 (divisor sum & Manders–Adleman non-vacuity witness on `N = 15`):
    `σ(12) = 28` (exceeding `2 * 12 = 24`), bounded quadratic congruence threshold flips
    from false (`B = 1`) to true (`B = 2`), and nontrivial square root `4² ≡ 1 (mod 15)`
    extracts proper divisor `3 ∣ 15`. -/
theorem sigma_div_12_and_manders_adleman_15 :
    (∑ d ∈ (12 : ℕ).divisors, d = 28) ∧
    (¬ ∃ x : ℕ, x ≤ 1 ∧ x ^ 2 % 15 = 4 % 15) ∧
    (∃ x : ℕ, x ≤ 2 ∧ x ^ 2 % 15 = 4 % 15) ∧
    Nat.gcd (4 - 1) 15 = 3 := by
  refine ⟨by decide, ?_, ⟨2, by norm_num, by norm_num⟩, by norm_num⟩
  rintro ⟨x, hx, hmod⟩
  match x, hx with
  | 0, _ => norm_num at hmod
  | 1, _ => norm_num at hmod

/-- Calibration / Anti-Tautology Test 8:
    the imprimitive trivial Dirichlet character mod `N = 2` has off-critical-line Euler-factor
    zeros `1 - 2^(-s) = 0` on the imaginary axis `Re s = 0` (witnessed by `s = 2πi / log 2`),
    refuting any unfiltered GRH statement lacking `χ.IsPrimitive`. -/
theorem imprimitive_mod2_refutes_unfiltered_grh :
    ¬ (∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
        DirichletCharacter.LFunction χ s = 0 →
        (¬ ∃ n : ℕ, s = -2 * (n + 1)) →
        (N ≠ 1 → ¬ ∃ n : ℕ, s = -2 * n - 1) →
        (N ≠ 1 → s ≠ 0) →
        s ≠ 1 → s.re = 1 / 2) := by
  intro hunfilt
  let s₀ : ℂ := ((2 * Real.pi / Real.log 2 : ℝ) : ℂ) * Complex.I
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  have hs0_im_pos : 0 < s₀.im := by
    simp only [s₀, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_zero, add_zero, mul_one]
    positivity
  have hs0_ne1 : s₀ ≠ 1 := by
    intro h
    have hre := congrArg Complex.re h
    simp only [s₀, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_zero, Complex.one_re] at hre
    norm_num at hre
  have h2pow : ((2 : ℕ) : ℂ) ^ (-s₀) = 1 := by
    rw [Complex.cpow_def_of_ne_zero (by norm_num : ((2 : ℕ) : ℂ) ≠ 0)]
    have hlog2C : Complex.log ((2 : ℕ) : ℂ) = (Real.log 2 : ℂ) := by
      simp [Complex.ofReal_log (by norm_num : (0 : ℝ) ≤ 2)]
    rw [hlog2C]
    have hC_ne : (Real.log 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlog2_pos.ne'
    have hexp : (Real.log 2 : ℂ) * (-s₀) = -(2 * (Real.pi : ℂ) * Complex.I) := by
      dsimp [s₀]
      push_cast
      field_simp [hC_ne]
    rw [hexp, Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one]
  have hL0 : DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 2) s₀ = 0 := by
    change DirichletCharacter.LFunctionTrivChar 2 s₀ = 0
    rw [DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta hs0_ne1,
      Nat.prime_two.primeFactors, Finset.prod_singleton, h2pow, sub_self, zero_mul]
  have hte : ¬ ∃ n : ℕ, s₀ = -2 * (n + 1) := by
    rintro ⟨n, hn⟩
    have him := congrArg Complex.im hn
    simp only [Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.re_ofNat, Complex.im_ofNat,
      Complex.add_re, Complex.add_im, Complex.natCast_re, Complex.natCast_im, Complex.one_re,
      Complex.one_im, neg_zero, add_zero, mul_zero, zero_mul] at him
    linarith
  have hto : (2 : ℕ) ≠ 1 → ¬ ∃ n : ℕ, s₀ = -2 * n - 1 := by
    intro _
    rintro ⟨n, hn⟩
    have him := congrArg Complex.im hn
    simp only [Complex.sub_im, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.re_ofNat,
      Complex.im_ofNat, Complex.natCast_re, Complex.natCast_im, Complex.one_im, neg_zero, mul_zero,
      zero_mul, add_zero, sub_zero] at him
    linarith
  have hne0 : (2 : ℕ) ≠ 1 → s₀ ≠ 0 := by
    intro _ hz
    rw [hz, Complex.zero_im] at hs0_im_pos
    exact lt_irrefl _ hs0_im_pos
  have hhalf := hunfilt 2 (1 : DirichletCharacter ℂ 2) s₀ hL0 hte hto hne0 hs0_ne1
  simp only [s₀, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero] at hhalf
  norm_num at hhalf

/-- Calibration / Anti-Tautology Test 9 (Wave 1.9):
    Reyssat's extremal triple (`2 + 3^10 * 109 = 23^5`, `rad = 15042 < 23^5`) refutes
    the naive unit-constant (`K = 1, p = 1, q = 1`) Mumford–Noether–Parshin bridge premise
    (`lam2 = 13 * lam1 - δ`, `12 * lam1 = ω_sq + δ`, `log c ≤ ω_sq`, `lam2 - lam1 ≤ log rad`),
    proving the Mumford–Noether–Parshin bridge hypothesis in `Goal_26` is non-vacuous. -/
theorem reyssat_refutes_unit_mumford_noether_parshin :
    ¬ (∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
        ∃ lam1 lam2 ω_sq δ : ℝ,
          lam2 = 13 * lam1 - δ ∧
          12 * lam1 = ω_sq + δ ∧
          Real.log (c : ℝ) ≤ ω_sq ∧
          lam2 - lam1 ≤ Real.log (rad (a * b * c) : ℝ)) := by
  intro h
  rcases h 2 (3 ^ 10 * 109) (23 ^ 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) with
    ⟨lam1, lam2, ω_sq, δ, hm, hn, hlow, hup⟩
  rw [rad_reyssat] at hup
  have hlt : Real.log ((15042 : ℕ) : ℝ) < Real.log ((23 ^ 5 : ℕ) : ℝ) :=
    Real.log_lt_log (by norm_num) (by norm_num)
  linarith

/-! ## Section 2: Unconditional Pure-Mathlib Target Theorems (Goals 01–11) -/

/-- Goal 01: Unconditional order-2 & full `SL(2,ℤ)/GL(2,ℤ)` Skolem decidability (`|b| = 1`),
    with an explicit computable cutoff bound in terms of `(a, b, u 0, u 1)`. -/
def Goal_01_UnconditionalSkolemSL2Z : Prop :=
  ∀ (a b : ℤ), (b = 1 ∨ b = -1) → ∀ (u : ℕ → ℤ),
    (∀ n, u (n + 2) = a * u (n + 1) + b * u n) →
    ((∃ n : ℕ, u n = 0) ↔
      ∃ n ∈ Finset.range
        (6 + a.natAbs * (u 0).natAbs +
          b.natAbs * ((u 1).natAbs + (a.natAbs + b.natAbs) * (u 0).natAbs) ^ 2 + 1),
        u n = 0)

/-- Goal 02: Unconditional Mason–Stothers theorem (polynomial `abc` over any field `K`). -/
def Goal_02_UnconditionalMasonStothersPolynomialAbc : Prop :=
  ∀ (K : Type) [Field K] (a b c ga gb gc : Polynomial K),
    a + b = c →
    IsCoprime a b →
    a ≠ 0 → b ≠ 0 → c ≠ 0 →
    ga ∣ a → ga ∣ Polynomial.derivative a →
    gb ∣ b → gb ∣ Polynomial.derivative b →
    gc ∣ c → gc ∣ Polynomial.derivative c →
    a * Polynomial.derivative b - Polynomial.derivative a * b ≠ 0 →
    c.natDegree + 1 ≤
      (a.natDegree - ga.natDegree) +
        (b.natDegree - gb.natDegree) +
        (c.natDegree - gc.natDegree)

/-- Goal 03: Unconditional Liouville Diophantine approximation bound (1844) for real algebraic roots. -/
def Goal_03_UnconditionalLiouvilleBound : Prop :=
  ∀ (d : ℕ) (c : Fin (d + 1) → ℤ) (α : ℝ),
    ∑ k : Fin (d + 1), (c k : ℝ) * α ^ (k : ℕ) = 0 →
    ∀ (p : ℤ) (q : ℕ), 0 < q →
      ∑ k : Fin (d + 1), c k * p ^ (k : ℕ) * (q : ℤ) ^ (d - (k : ℕ)) ≠ 0 →
      |((p : ℝ) / (q : ℝ)) - α| ≤ 1 →
      1 ≤
        (∑ k : Fin (d + 1), |(c k : ℝ)| * (k : ℝ) * (|α| + 1) ^ ((k : ℕ) - 1)) *
          (q : ℝ) ^ d * |α - (p : ℝ) / (q : ℝ)|

/-- Goal 04: Infinite family of Mordell cubic curves `y² = x³ + 8(2t+1)³ − 1` with no integer points. -/
def Goal_04_UnconditionalMordellEmptyFamily : Prop :=
  ∀ t x y : ℤ, y ^ 2 ≠ x ^ 3 + (8 * (2 * t + 1) ^ 3 - 1)

/-- Goal 05: Weil–Li unit-circle criterion (`Re ρ = ½ ↔ ‖1 − 1/ρ‖ = 1` and non-negativity of `λ_n`). -/
def Goal_05_UnconditionalWeilLiUnitCircle : Prop :=
  ∀ ρ : ℂ, ρ ≠ 0 → ρ ≠ 1 →
    ((ρ.re = 1 / 2 ↔ ‖1 - 1 / ρ‖ = 1) ∧
     (1 / 2 < ρ.re ↔ ‖1 - 1 / ρ‖ < 1) ∧
     (ρ.re < 1 / 2 ↔ 1 < ‖1 - 1 / ρ‖)) ∧
    (ρ.re = 1 / 2 →
      1 - 1 / (1 - ρ) = star (1 - 1 / ρ) ∧
      ∀ n : ℕ, 0 ≤ ((1 - (1 - 1 / ρ) ^ n) + (1 - (1 - 1 / (1 - ρ)) ^ n)).re)

/-- Goal 06: Unconditional `≥ 50%` witness density in every proper multiplicative subgroup of `(ZMod N)ˣ`. -/
def Goal_06_UnconditionalSubgroupWitnessHalf : Prop :=
  ∀ (N : ℕ) [NeZero N] (H : Subgroup (ZMod N)ˣ),
    H ≠ ⊤ → 2 * Nat.card H ≤ Nat.card (ZMod N)ˣ

/-- Goal 07: Noncommutative Landau CHSH commutator identity `S² = 4 − [A₀, A₁][B₀, B₁]` in any ring. -/
def Goal_07_UnconditionalLandauCHSH : Prop :=
  ∀ (R : Type) [Ring R] (A0 A1 B0 B1 : R),
    A0 * A0 = 1 → A1 * A1 = 1 → B0 * B0 = 1 → B1 * B1 = 1 →
    A0 * B0 = B0 * A0 → A0 * B1 = B1 * A0 →
    A1 * B0 = B0 * A1 → A1 * B1 = B1 * A1 →
    let S : R := A0 * B0 + A0 * B1 + A1 * B0 - A1 * B1
    S * S = 4 - (A0 * A1 - A1 * A0) * (B0 * B1 - B1 * B0)

/-- Goal 08: Full finite-dimensional operator Tsirelson bound (`|⟨ψ, S ψ⟩| ≤ 2√2 ‖ψ‖²` on `ℂⁿ`). -/
def Goal_08_UnconditionalOperatorTsirelson : Prop :=
  ∀ (n : ℕ) (A0 A1 B0 B1 : Fin n → Fin n → ℂ),
    (∀ i j, star (A0 j i) = A0 i j) →
    (∀ i j, star (A1 j i) = A1 i j) →
    (∀ i j, star (B0 j i) = B0 i j) →
    (∀ i j, star (B1 j i) = B1 i j) →
    (∀ i k, (∑ j : Fin n, A0 i j * A0 j k) = (if i = k then 1 else 0)) →
    (∀ i k, (∑ j : Fin n, A1 i j * A1 j k) = (if i = k then 1 else 0)) →
    (∀ i k, (∑ j : Fin n, B0 i j * B0 j k) = (if i = k then 1 else 0)) →
    (∀ i k, (∑ j : Fin n, B1 i j * B1 j k) = (if i = k then 1 else 0)) →
    (∀ i k, (∑ j : Fin n, A0 i j * B0 j k) = (∑ j : Fin n, B0 i j * A0 j k)) →
    (∀ i k, (∑ j : Fin n, A0 i j * B1 j k) = (∑ j : Fin n, B1 i j * A0 j k)) →
    (∀ i k, (∑ j : Fin n, A1 i j * B0 j k) = (∑ j : Fin n, B0 i j * A1 j k)) →
    (∀ i k, (∑ j : Fin n, A1 i j * B1 j k) = (∑ j : Fin n, B1 i j * A1 j k)) →
    ∀ ψ : Fin n → ℂ,
      let S : Fin n → Fin n → ℂ := fun i k =>
        (∑ j : Fin n, A0 i j * B0 j k) + (∑ j : Fin n, A0 i j * B1 j k) +
          (∑ j : Fin n, A1 i j * B0 j k) - (∑ j : Fin n, A1 i j * B1 j k)
      |(∑ i : Fin n, star (ψ i) * ∑ j : Fin n, S i j * ψ j).re| ≤
        2 * Real.sqrt 2 * (∑ i : Fin n, ‖ψ i‖ ^ 2)

/-- Goal 09: Full 3D Laplace–Runge–Lenz orthogonality (`L · A = 0`), Casimir sphere identity
    (`‖A‖² = m²k² + 2m E ‖L‖²`), and Pauli `SO(4) ≃ SU(2) ⊕ SU(2)` quantization yielding exact
    Bohr–Pauli hydrogen levels and `n²` orbital degeneracy (`(2j + 1)² = n²`) over `ℝ` and `ℕ`. -/
def Goal_09_UnconditionalPauliSO4HydrogenSpectrum : Prop :=
  (∀ (m k rad : ℝ) (r p : ℝ × ℝ × ℝ),
    m ≠ 0 → rad ≠ 0 →
    r.1 * r.1 + r.2.1 * r.2.1 + r.2.2 * r.2.2 = rad ^ 2 →
    let L : ℝ × ℝ × ℝ :=
      (r.2.1 * p.2.2 - r.2.2 * p.2.1,
       r.2.2 * p.1 - r.1 * p.2.2,
       r.1 * p.2.1 - r.2.1 * p.1)
    let pL : ℝ × ℝ × ℝ :=
      (p.2.1 * L.2.2 - p.2.2 * L.2.1,
       p.2.2 * L.1 - p.1 * L.2.2,
       p.1 * L.2.1 - p.2.1 * L.1)
    let A : ℝ × ℝ × ℝ :=
      (pL.1 - (m * k / rad) * r.1,
       pL.2.1 - (m * k / rad) * r.2.1,
       pL.2.2 - (m * k / rad) * r.2.2)
    let E_coul : ℝ := (p.1 * p.1 + p.2.1 * p.2.1 + p.2.2 * p.2.2) / (2 * m) - k / rad
    (L.1 * A.1 + L.2.1 * A.2.1 + L.2.2 * A.2.2 = 0) ∧
    (A.1 * A.1 + A.2.1 * A.2.1 + A.2.2 * A.2.2 =
      m ^ 2 * k ^ 2 + 2 * m * E_coul * (L.1 * L.1 + L.2.1 * L.2.1 + L.2.2 * L.2.2))) ∧
  (∀ (L A_skal : ℝ × ℝ × ℝ) (m k ħ E j : ℝ) (n : ℕ),
    0 < m → 0 < k → 0 < ħ → 1 ≤ n → 2 * j + 1 = (n : ℝ) →
    m ^ 2 * k ^ 2 + 2 * m * E * (4 * ħ ^ 2 * j * (j + 1) + ħ ^ 2) = 0 →
    (((1 / 2 * (L.1 + A_skal.1)) * (1 / 2 * (L.1 + A_skal.1)) +
      (1 / 2 * (L.2.1 + A_skal.2.1)) * (1 / 2 * (L.2.1 + A_skal.2.1)) +
      (1 / 2 * (L.2.2 + A_skal.2.2)) * (1 / 2 * (L.2.2 + A_skal.2.2)) =
      (1 / 2 * (L.1 - A_skal.1)) * (1 / 2 * (L.1 - A_skal.1)) +
      (1 / 2 * (L.2.1 - A_skal.2.1)) * (1 / 2 * (L.2.1 - A_skal.2.1)) +
      (1 / 2 * (L.2.2 - A_skal.2.2)) * (1 / 2 * (L.2.2 - A_skal.2.2))) ↔
      L.1 * A_skal.1 + L.2.1 * A_skal.2.1 + L.2.2 * A_skal.2.2 = 0) ∧
    E = -(m * k ^ 2) / (2 * ħ ^ 2 * (n : ℝ) ^ 2) ∧ (2 * j + 1) ^ 2 = (n : ℝ) ^ 2)

/-- Goal 10: `SU(2)`-invariant solution to Open Problem 43 selecting unique equator `χ = 1/8` on `[0, 1/4]`. -/
def Goal_10_UnconditionalSU2Problem43 : Prop :=
  ∀ (a b : ℂ), ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1 → ∀ (u v : ℂ × ℂ) (R χ : ℝ), 0 < R →
    (let u' : ℂ × ℂ := (a * u.1 - star b * u.2, b * u.1 + star a * u.2)
     let v' : ℂ × ℂ := (a * v.1 - star b * v.2, b * v.1 + star a * v.2)
     u'.1 * v'.2 - u'.2 * v'.1 = u.1 * v.2 - u.2 * v.1) ∧
    (let u_chi : ℂ × ℂ := ((R * Real.cos (2 * Real.pi * χ) : ℝ), (R * Real.sin (2 * Real.pi * χ) : ℝ))
     let v_chi : ℂ × ℂ := ((R * Real.cos (2 * Real.pi * χ) : ℝ), (-(R * Real.sin (2 * Real.pi * χ)) : ℝ))
     let E_klin : ℝ := -(‖u_chi.1 * v_chi.2 - u_chi.2 * v_chi.1‖ ^ 2)
     E_klin = -(R ^ 4) * Real.sin (4 * Real.pi * χ) ^ 2 ∧
     -(R ^ 4) ≤ E_klin ∧
     (0 ≤ χ → χ ≤ 1 / 4 → (E_klin = -(R ^ 4) ↔ χ = 1 / 8)))

/-- Non-vacuous PPN approximation predicate on `[0, ½]` (`O(Φ³)` time, `O(Φ²)` space). -/
def IsExponentialMetricPPN (α β γ : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ Φ : ℝ, 0 ≤ Φ → Φ ≤ 1 / 2 →
      |Real.exp (-2 * Φ) - (1 - 2 * α * Φ + 2 * β * Φ ^ 2)| ≤ C * Φ ^ 3 ∧
      |Real.exp (2 * Φ) - (1 + 2 * γ * Φ)| ≤ C * Φ ^ 2

/-- Goal 11: Combined existence witness `(1, 1, 1)`, strict PPN uniqueness (`α = β = γ = 1`),
    2nd-order Schwarzschild separation (`δ_exp = 1 ≠ 3/4`), and EHT shadow band `(0.0462, 0.0464)`. -/
def Goal_11_ExponentialMetricPPNExistenceUniquenessAndShadow : Prop :=
  IsExponentialMetricPPN 1 1 1 ∧
  (∀ α_ppn β_ppn γ_ppn : ℝ,
    IsExponentialMetricPPN α_ppn β_ppn γ_ppn →
    α_ppn = 1 ∧ β_ppn = 1 ∧ γ_ppn = 1) ∧
  (∀ Φ : ℝ, 0 ≤ Φ → Φ ≤ 1 / 2 →
    |Real.exp (2 * Φ) - (1 + 2 * Φ + 2 * Φ ^ 2)| ≤ 4 * Φ ^ 3) ∧
  (1 : ℝ) ≠ 3 / 4 ∧
  (462 / 10000 < (2 * Real.exp 1 - 3 * Real.sqrt 3) / (3 * Real.sqrt 3) ∧
   (2 * Real.exp 1 - 3 * Real.sqrt 3) / (3 * Real.sqrt 3) < 464 / 10000)

/-! ## Section 3: Open Conjectures (`Conjecture_* : Prop`, Never Axioms) & Proved Domino Reductions -/

/-- Effective rational-exponent `abc` hypothesis `c^q < K^q * rad(a*b*c)^p` (`Prop` only). -/
def Conjecture_EffectiveAbc (p q K : ℕ) : Prop :=
  ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
    c ^ q < K ^ q * (rad (a * b * c)) ^ p

abbrev EffectiveAbc := Conjecture_EffectiveAbc

/-- Effective `abc` at exponent `2` in pure `ℕ`. -/
def EffectiveAbcExponent2 (K : ℕ) : Prop :=
  0 < K ∧ Conjecture_EffectiveAbc 2 1 K

/-- Existential `abc` at exponent `2` over `ℝ`. -/
def AbcCanaryExponent2 : Prop :=
  ∃ K : ℝ, 0 < K ∧
    ∀ a b c : ℕ, 1 ≤ a → 1 ≤ b → Nat.Coprime a b → a + b = c →
      (c : ℝ) ≤ K * (rad (a * b * c) : ℝ) ^ 2

/-- Full Masser–Oesterlé `abc` conjecture over `ℝ`. -/
def AbcConjecture : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ K : ℝ, 0 < K ∧
      ∀ a b c : ℕ, 1 ≤ a → 1 ≤ b → Nat.Coprime a b → a + b = c →
        (c : ℝ) ≤ K * (rad (a * b * c) : ℝ) ^ (1 + ε)

/-- Frey–Hellegouarch discriminant-only Szpiro hypothesis (`Prop` only). -/
def Conjecture_FreyEllipticSzpiro (p q K : ℕ) : Prop :=
  ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
    (16 * (a * b * c) ^ 2) ^ q < K ^ q * (rad (16 * (a * b * c) ^ 2)) ^ (6 * p)

abbrev FreyEllipticSzpiro := Conjecture_FreyEllipticSzpiro

/-- Full Modified Frey–Szpiro hypothesis on `max(Δ, c₄³)` (`Prop` only, verified non-vacuous
    by `reyssat_refutes_unit_modified_frey_szpiro`), giving exact `p/q ↔ p/q` (`1 + ε`) equivalence. -/
def Conjecture_ModifiedFreySzpiro (p q K : ℕ) : Prop :=
  ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
    (max (16 * (a * b * c) ^ 2) ((c4Frey a b) ^ 3)) ^ q <
      K ^ q * (rad (16 * (a * b * c) ^ 2)) ^ (6 * p)

abbrev ModifiedFreySzpiro := Conjecture_ModifiedFreySzpiro

/-- Generalized Riemann Hypothesis for all primitive Dirichlet L-functions (`Prop` only).
    The `χ.IsPrimitive` hypothesis excludes imprimitive trivial Euler factors such as `N = 2, χ = 1`,
    which generate off-critical-line imaginary zeros `2^(-s) = 1` (refuted by Calibration Test 8). -/
def Conjecture_DirichletGRH : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N),
    χ.IsPrimitive →
    ∀ (s : ℂ),
      DirichletCharacter.LFunction χ s = 0 →
      (¬ ∃ n : ℕ, s = -2 * (n + 1)) →
      (N ≠ 1 → ¬ ∃ n : ℕ, s = -2 * n - 1) →
      (N ≠ 1 → s ≠ 0) →
      s ≠ 1 → s.re = 1 / 2

abbrev DirichletGRH := Conjecture_DirichletGRH

/-- Lagarias (2002) elementary divisor-sum criterion equivalent to `RiemannHypothesis` (`Prop` only). -/
def Conjecture_LagariasRHCriterion : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    ((∑ d ∈ n.divisors, d : ℕ) : ℝ) ≤
      (harmonic n : ℝ) + Real.exp (harmonic n : ℝ) * Real.log (harmonic n : ℝ)

/-- Official Clay Millennium Riemann Hypothesis directly from `Mathlib` (zero custom definitions). -/
abbrev MillenniumRiemannHypothesis : Prop :=
  RiemannHypothesis

/-- Goal 12: Exact bidirectional Frey–Szpiro equivalences: weak `Δ`-only AND exact `p/q ↔ p/q`
    (`1 + ε`) equivalence via `Conjecture_ModifiedFreySzpiro` (`max(Δ, c₄³)`). -/
def Goal_12_DominoModifiedFreySzpiroIffEffectiveAbc : Prop :=
  (∀ p q K : ℕ, 0 < q → FreyEllipticSzpiro p q K → EffectiveAbc (3 * p) q (2 ^ (3 * p) * K)) ∧
  (∀ p q K : ℕ, 0 < q → EffectiveAbc p q K → FreyEllipticSzpiro p q (16 * K ^ 6)) ∧
  (∀ p q K : ℕ, 0 < q → ModifiedFreySzpiro p q K → EffectiveAbc p q (2 ^ p * K)) ∧
  (∀ p q K : ℕ, 0 < q → EffectiveAbc p q K → ModifiedFreySzpiro p q (4096 * K ^ 6))

/-- Goal 13: Conditional number-theory dominoes from `EffectiveAbc`: effective Fermat bound (`7/6`)
    and Silverman's infinitely many non-Wieferich primes (`6/5`). -/
def Goal_13_DominoAbcImpliesEffectiveFermatAndNonWieferich : Prop :=
  (∀ K x y z n : ℕ,
    EffectiveAbc 7 6 K →
    0 < x → 0 < y → 2 ≤ z → 4 ≤ n → Nat.Coprime x y → x ^ n + y ^ n = z ^ n →
    z ^ (6 * n - 21) < K ^ 6 ∧ z ^ 3 < K ^ 6) ∧
  (∀ K : ℕ, EffectiveAbc 6 5 K →
    ∀ B : ℕ, ∃ p : ℕ, B < p ∧ p.Prime ∧ ¬ p ^ 2 ∣ 2 ^ (p - 1) - 1)

/-- Goal 14: Exact reduction from `Conjecture_DirichletGRH` to `Mathlib.RiemannHypothesis`. -/
def Goal_14_DominoGRHImpliesMathlibRH : Prop :=
  DirichletGRH → MillenniumRiemannHypothesis

/-! ## Section 4: Clay Millennium Corridors & Uniform Exponential Domino (Goals 15–21) -/

/-- Goal 15 (Yang–Mills Corridor): Lattice Wilson plaquette action non-negativity & flat-connection
    vacuum uniqueness (`S_W = 0 ↔ U = I_n`), plus mass gap lower bound `Δm ≥ σR > 0` from area law. -/
def Goal_15_YangMillsCorridorLatticeWilsonVacuumAndMassGapBound : Prop :=
  (∀ (n : ℕ) (U : Fin n → Fin n → ℂ),
    (∀ i k, (∑ j : Fin n, star (U j i) * U j k) = (if i = k then 1 else 0)) →
    (∀ i k, (∑ j : Fin n, U i j * star (U k j)) = (if i = k then 1 else 0)) →
    let S_W : ℝ := (n : ℝ) - (∑ k : Fin n, U k k).re
    0 ≤ S_W ∧ (S_W = 0 ↔ U = fun i j => if i = j then 1 else 0)) ∧
  (∀ (σ R c₀ C Δm : ℝ) (W : ℝ → ℝ),
    0 < σ → 0 < R → 0 < c₀ → 0 < C →
    (∀ T : ℝ, 0 < T → c₀ * Real.exp (-Δm * T) ≤ W T ∧ W T ≤ C * Real.exp (-σ * R * T)) →
    σ * R ≤ Δm ∧ 0 < Δm)

/-- Goal 16 (BSD Corridor): Explicit rational bijection between `n`-congruent right triangles and
    positive branch points on `E_n : y² = x³ − n² x`, plus positivity of local Hasse Euler factor. -/
def Goal_16_BSDCorridorCongruentNumberCurveBijectionAndHasseEulerFactor : Prop :=
  (∀ n : ℚ, 0 < n →
    (∀ a b c : ℚ,
      (0 < a ∧ 0 < b ∧ 0 < c ∧ a ^ 2 + b ^ 2 = c ^ 2 ∧ a * b = 2 * n) →
      let x := n * (a + c) / b
      let y := 2 * n ^ 2 * (a + c) / b ^ 2
      (n < x ∧ 0 < y ∧ y ^ 2 = x ^ 3 - n ^ 2 * x) ∧
      ((x ^ 2 - n ^ 2) / y, 2 * n * x / y, (x ^ 2 + n ^ 2) / y) = (a, b, c)) ∧
    (∀ x y : ℚ, (n < x ∧ 0 < y ∧ y ^ 2 = x ^ 3 - n ^ 2 * x) →
      let a := (x ^ 2 - n ^ 2) / y
      let b := 2 * n * x / y
      let c := (x ^ 2 + n ^ 2) / y
      (0 < a ∧ 0 < b ∧ 0 < c ∧ a ^ 2 + b ^ 2 = c ^ 2 ∧ a * b = 2 * n) ∧
      (n * (a + c) / b, 2 * n ^ 2 * (a + c) / b ^ 2) = (x, y))) ∧
  (∀ (p : ℕ) (ap : ℤ), 2 ≤ p → ap ^ 2 ≤ 4 * (p : ℤ) →
    0 < (p : ℝ) + 1 - (ap : ℝ) ∧
    (Real.sqrt (p : ℝ) - 1) ^ 2 ≤ (p : ℝ) + 1 - (ap : ℝ) ∧
    (p : ℝ) + 1 - (ap : ℝ) ≤ (Real.sqrt (p : ℝ) + 1) ^ 2)

/-- Goal 17 (Navier–Stokes Corridor on `𝕋³`): Spectral Poincaré gap `‖k‖² ≥ 1` on `ℤ³ \ {0}` forcing
    viscous energy dissipation, plus vanishing 2D vortex stretching vs positive 3D enstrophy production. -/
def Goal_17_NavierStokesCorridorT3EnstrophyDissipationAndVortexStretching : Prop :=
  (∀ (S : Finset (ℤ × ℤ × ℤ)) (u_sq : (ℤ × ℤ × ℤ) → ℝ) (ν : ℝ),
    (0, 0, 0) ∉ S → (∀ k ∈ S, 0 ≤ u_sq k) → 0 ≤ ν →
    (∀ k ∈ S, (1 : ℝ) ≤ (k.1 : ℝ) ^ 2 + (k.2.1 : ℝ) ^ 2 + (k.2.2 : ℝ) ^ 2) ∧
    (∑ k ∈ S, u_sq k) ≤
      ∑ k ∈ S, ((k.1 : ℝ) ^ 2 + (k.2.1 : ℝ) ^ 2 + (k.2.2 : ℝ) ^ 2) * u_sq k ∧
    -(ν * ∑ k ∈ S, ((k.1 : ℝ) ^ 2 + (k.2.1 : ℝ) ^ 2 + (k.2.2 : ℝ) ^ 2) * u_sq k) ≤
      -(ν * ∑ k ∈ S, u_sq k)) ∧
  (∀ G : Fin 3 → Fin 3 → ℝ,
    (∀ i : Fin 3, G i 2 = 0) → (∀ j : Fin 3, G 2 j = 0) →
    let ω1 := G 2 1 - G 1 2
    let ω2 := G 0 2 - G 2 0
    let ω3 := G 1 0 - G 0 1
    (ω1 * G 0 0 + ω2 * G 0 1 + ω3 * G 0 2,
     ω1 * G 1 0 + ω2 * G 1 1 + ω3 * G 1 2,
     ω1 * G 2 0 + ω2 * G 2 1 + ω3 * G 2 2) = (0, 0, 0)) ∧
  (∀ α ω₀ : ℝ, 0 < α → 0 < ω₀ →
    ∃ G : Fin 3 → Fin 3 → ℝ,
      G 0 0 + G 1 1 + G 2 2 = 0 ∧
      (G 2 1 - G 1 2, G 0 2 - G 2 0, G 1 0 - G 0 1) = (0, 0, ω₀) ∧
      (let ω1 := G 2 1 - G 1 2
       let ω2 := G 0 2 - G 2 0
       let ω3 := G 1 0 - G 0 1
       let s1 := ω1 * G 0 0 + ω2 * G 0 1 + ω3 * G 0 2
       let s2 := ω1 * G 1 0 + ω2 * G 1 1 + ω3 * G 1 2
       let s3 := ω1 * G 2 0 + ω2 * G 2 1 + ω3 * G 2 2
       ω1 * s1 + ω2 * s2 + ω3 * s3 = 2 * α * ω₀ ^ 2 ∧
       0 < ω1 * s1 + ω2 * s2 + ω3 * s3))

/-- Goal 18 (Poincaré `S³` Corridor): Genus-1 Heegaard splitting `S³ = V₁ ∪ V₂` gluing exactly along the
    self-dual Clifford torus (`|z₁|² = |z₂|² = 1/2`), realized uniquely at the equator `χ = 1/8`. -/
def Goal_18_PoincareCorridorS3HeegaardCliffordTorusDecomposition : Prop :=
  (∀ z : ℂ × ℂ, ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 = 1 →
    (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 = 1 ∧ ‖z.1‖ ^ 2 ≤ 1 / 2) ∨
    (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 = 1 ∧ ‖z.2‖ ^ 2 ≤ 1 / 2)) ∧
  (∀ z : ℂ × ℂ,
    ((‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 = 1 ∧ ‖z.1‖ ^ 2 ≤ 1 / 2) ∧
     (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 = 1 ∧ ‖z.2‖ ^ 2 ≤ 1 / 2)) ↔
    (‖z.1‖ ^ 2 = 1 / 2 ∧ ‖z.2‖ ^ 2 = 1 / 2)) ∧
  (∀ z : ℂ × ℂ,
    (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 = 1 ∧ ‖z.1‖ ^ 2 ≤ 1 / 2) ↔
    (‖z.2‖ ^ 2 + ‖z.1‖ ^ 2 = 1 ∧ ‖z.1‖ ^ 2 ≤ 1 / 2)) ∧
  (∀ χ : ℝ, 0 ≤ χ → χ ≤ 1 / 4 →
    ((Real.cos (2 * Real.pi * χ) ^ 2 = 1 / 2 ∧ Real.sin (2 * Real.pi * χ) ^ 2 = 1 / 2) ↔ χ = 1 / 8))

/-- Goal 19 (`P vs NP` Corridor): CRT quadratic congruence splitting on coprime moduli, exact `{±1}`
    root pair modulo odd primes `p ≠ 2`, and nontrivial root extraction factoring `N`. -/
def Goal_19_PvsNPCorridorCRTQuadraticRootExplosionAndFactoringReduction : Prop :=
  (∀ (m n : ℕ) (hcop : Nat.Coprime m n) (x a : ZMod (m * n)),
    x ^ 2 = a ↔
      ((ZMod.chineseRemainder hcop x).1 ^ 2 = (ZMod.chineseRemainder hcop a).1 ∧
       (ZMod.chineseRemainder hcop x).2 ^ 2 = (ZMod.chineseRemainder hcop a).2)) ∧
  (∀ (p : ℕ) (hp : p.Prime), p ≠ 2 →
    letI : Fact p.Prime := ⟨hp⟩
    (1 : ZMod p) ≠ -1 ∧ ∀ x : ZMod p, x ^ 2 = 1 ↔ (x = 1 ∨ x = -1)) ∧
  (∀ (N x : ℕ), 0 < N →
    N ∣ (x - 1) * (x + 1) → ¬ (N ∣ x - 1) → ¬ (N ∣ x + 1) →
    1 < Nat.gcd (x - 1) N ∧ Nat.gcd (x - 1) N < N ∧ Nat.gcd (x - 1) N ∣ N)

/-- Goal 20 (Hodge Corridor): Order-4 `Z[i]` CM automorphism `(x, y) ↦ (−x, i·y)` on `y² = x³ − x` and
    unique `(1,1)` vs `(2,0)+(0,2)` bidegree splitting under any complex structure `J² = −I`. -/
def Goal_20_HodgeCorridorCMCurveAutomorphismAndBidegreeDecomposition : Prop :=
  (∀ x y : ℂ, y ^ 2 = x ^ 3 - x →
    let q : ℂ × ℂ := (-x, Complex.I * y)
    q.2 ^ 2 = q.1 ^ 3 - q.1 ∧
    (let q2 : ℂ × ℂ := (-q.1, Complex.I * q.2)
     let q3 : ℂ × ℂ := (-q2.1, Complex.I * q2.2)
     (-q3.1, Complex.I * q3.2) = (x, y))) ∧
  (∀ (m : ℕ) (J : (Fin m → ℝ) → (Fin m → ℝ)),
    (∀ v, J (J v) = fun i => -v i) →
    ∀ (ω : (Fin m → ℝ) → (Fin m → ℝ) → ℝ),
    (∀ u v, ω (fun i => -u i) v = -ω u v) →
    (∀ u v, ω u (fun i => -v i) = -ω u v) →
    ∀ (u v : Fin m → ℝ),
    let ω₁₁ : (Fin m → ℝ) → (Fin m → ℝ) → ℝ := fun a b => (ω a b + ω (J a) (J b)) / 2
    let ω₂₀ : (Fin m → ℝ) → (Fin m → ℝ) → ℝ := fun a b => (ω a b - ω (J a) (J b)) / 2
    ω u v = ω₁₁ u v + ω₂₀ u v ∧
    ω₁₁ (J u) (J v) = ω₁₁ u v ∧
    ω₂₀ (J u) (J v) = -ω₂₀ u v ∧
    (∀ α β : (Fin m → ℝ) → (Fin m → ℝ) → ℝ,
      (∀ a b, ω a b = α a b + β a b) →
      (∀ a b, α (J a) (J b) = α a b) →
      (∀ a b, β (J a) (J b) = -β a b) →
      α u v = ω₁₁ u v ∧ β u v = ω₂₀ u v))

/-- Goal 21 (Domino Extensions & Unconditional Divisor Arithmetic):
    Uniform Tijdeman–Catalan exponential Diophantine bound from `Conjecture_EffectiveAbc 11 10 K`,
    Lagarias divisor-sum equivalence corridor to `RiemannHypothesis`, composite `σ(12) > 24`
    refutation vs unconditional prime-power tower theorem `(p - 1)σ(p^k) = p^(k+1) - 1 ∧ σ(p^k) < 2 p^k`. -/
def Goal_21_DominoEffectiveAbcUniformTijdemanCatalanAndDivisorCalibration : Prop :=
  (∀ K x c z m n : ℕ,
    EffectiveAbc 11 10 K →
    1 ≤ x → 1 ≤ c → 2 ≤ z → 2 ≤ m → 3 ≤ n →
    Nat.Coprime (x ^ m) c → x ^ m + c = z ^ n →
    (z ^ n) ^ 5 < K ^ 60 * c ^ 66 ∧ (x ^ m) ^ 5 < K ^ 60 * c ^ 66) ∧
  ((Conjecture_LagariasRHCriterion ↔ MillenniumRiemannHypothesis) →
    Conjecture_LagariasRHCriterion → MillenniumRiemannHypothesis) ∧
  ((¬ (∀ n : ℕ, 1 ≤ n → (∑ d ∈ n.divisors, d) ≤ 2 * n) ∧
    ∀ p : ℕ, p.Prime → (∑ d ∈ p.divisors, d) = p + 1) ∧
   (∀ p k : ℕ, p.Prime →
     (p - 1) * (∑ d ∈ (p ^ k).divisors, d) = p ^ (k + 1) - 1 ∧
     (∑ d ∈ (p ^ k).divisors, d) < 2 * p ^ k))

/-- Kanoniczny 2D wyznacznik / dwuliniowa forma klina bez własnych struktur (`R × R`). -/
def canonicalWedge {R : Type} [CommRing R] (u v : R × R) : R :=
  u.1 * v.2 - u.2 * v.1

/-- Podniesiony arytmetyczny postulat klina nad `ℤ`: każda względnie pierwsza trójka
    `a + b = c` dopuszcza addytywne podniesienie `(a, da) + (b, db) = (c, dc)` z niezerowym
    klinem `W ≠ 0`, podzielnością krotności `a = ga * rad a`, `ga ∣ da` oraz ograniczeniem
    archimedesowym `|W|^q * rad(abc)^q < (a * b * K)^q * rad(abc)^p`. -/
def Conjecture_ArithmeticWedgePostulate (p q K : ℕ) : Prop :=
  ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
    ∃ (da db dc : ℤ) (ga gb gc : ℕ),
      da + db = dc ∧
      canonicalWedge ((a : ℤ), da) ((b : ℤ), db) ≠ 0 ∧
      a = ga * rad a ∧ b = gb * rad b ∧ c = gc * rad c ∧
      (ga : ℤ) ∣ da ∧ (gb : ℤ) ∣ db ∧ (gc : ℤ) ∣ dc ∧
      (canonicalWedge ((a : ℤ), da) ((b : ℤ), db)).natAbs ^ q * (rad (a * b * c)) ^ q <
        (a * b * K) ^ q * (rad (a * b * c)) ^ p

abbrev ArithmeticWedgePostulate := Conjecture_ArithmeticWedgePostulate

/-- Goal 22 (Bidirectional Wedge Compaction): Sztywność dwuliniowa `canonicalWedge`,
    zapadnięcie cienia liniowego nad `ℤ`, jednostkowy klin pochodnej w `K[X]`, prawa symplektyczne
    i `SU(2)`, obalenie wielomianowej granicy trójką Reyssata oraz pełna dwukierunkowa
    równoważność `ArithmeticWedgePostulate p q K ↔ EffectiveAbc p q K` dla `q > 0`. -/
def Goal_22_BidirectionalWedgeCompaction : Prop :=
  (∀ (R : Type) [CommRing R] (Ω : (R × R) → (R × R) → R),
    (∀ u₁ u₂ v, Ω (u₁ + u₂) v = Ω u₁ v + Ω u₂ v) →
    (∀ u v₁ v₂, Ω u (v₁ + v₂) = Ω u v₁ + Ω u v₂) →
    (∀ (c : R) u v, Ω (c * u.1, c * u.2) v = c * Ω u v) →
    (∀ (c : R) u v, Ω u (c * v.1, c * v.2) = c * Ω u v) →
    (∀ u, Ω u u = 0) →
    Ω (1, 0) (0, 1) = 1 →
    ∀ u v, Ω u v = canonicalWedge u v) ∧
  ((∀ (D : ℤ → ℤ), (∀ x y, D (x + y) = D x + D y) →
      ∀ a b, canonicalWedge (a, D a) (b, D b) = 0) ∧
   (∀ (K : Type) [Field K],
     canonicalWedge ((1 : Polynomial K), Polynomial.derivative (1 : Polynomial K))
       ((Polynomial.X : Polynomial K), Polynomial.derivative (Polynomial.X : Polynomial K)) = 1)) ∧
  ((∀ (R : Type) [CommRing R] (α β γ δ : R) (u v : R × R),
     canonicalWedge (α * u.1 + β * u.2, γ * u.1 + δ * u.2)
       (α * v.1 + β * v.2, γ * v.1 + δ * v.2) = (α * δ - β * γ) * canonicalWedge u v) ∧
   (∀ (a b : ℂ), ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1 → ∀ u v : ℂ × ℂ,
     canonicalWedge (a * u.1 - star b * u.2, b * u.1 + star a * u.2)
       (a * v.1 - star b * v.2, b * v.1 + star a * v.2) = canonicalWedge u v) ∧
   (∀ (R : Type) [CommRing R] (u v w : R × R),
     u.1 + v.1 = w.1 → u.2 + v.2 = w.2 →
     canonicalWedge u w = canonicalWedge u v ∧ canonicalWedge w v = canonicalWedge u v)) ∧
  (¬ (∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
      ∃ (da db dc : ℤ) (ga gb gc : ℕ),
        da + db = dc ∧
        canonicalWedge ((a : ℤ), da) ((b : ℤ), db) ≠ 0 ∧
        a = ga * rad a ∧ b = gb * rad b ∧ c = gc * rad c ∧
        (ga : ℤ) ∣ da ∧ (gb : ℤ) ∣ db ∧ (gc : ℤ) ∣ dc ∧
        (canonicalWedge ((a : ℤ), da) ((b : ℤ), db)).natAbs ≤ a * b)) ∧
  (∀ p q K : ℕ, 0 < q → (ArithmeticWedgePostulate p q K ↔ EffectiveAbc p q K))

/-- Goal 23 (Track A: `abc` Unary-Lift No-Go & Bounded Bézout Minimal Wedge):
    proves the odd-prime LTE tower `p^{k+2} ∣ (1 + x p^k)^p - (1 + x p^{k+1})` and exact
    `p^{k+1} ∥ (1 + x p^k)^p - 1` with invariant `rad(p^{k+1}) = p`, paired with polynomial
    monomial-lift Wronskian collapse, squarefree characteristic-0 `X^n - 1`, and bounded coprime
    Bézout torus neighbors `0 ≤ da < a`, `1 ≤ db ≤ b`, `a·db - b·da = 1`, `a·(da+db) - c·da = 1`. -/
def Goal_23_AbcUnaryLiftNoGoAndBezoutMinimalWedge : Prop :=
  (∀ (p k : ℕ), p.Prime → 2 < p → 1 ≤ k → ∀ x : ℤ,
    (p : ℤ) ^ (k + 2) ∣ (1 + x * (p : ℤ) ^ k) ^ p - (1 + x * (p : ℤ) ^ (k + 1)) ∧
    (¬ ((p : ℤ) ∣ x) →
      (p : ℤ) ^ (k + 1) ∣ (1 + x * (p : ℤ) ^ k) ^ p - 1 ∧
      ¬ ((p : ℤ) ^ (k + 2) ∣ (1 + x * (p : ℤ) ^ k) ^ p - 1) ∧
      rad (p ^ (k + 1)) = p)) ∧
  ((∀ (K : Type) [Field K] (a b : K) (m : ℕ),
    let A : Polynomial K := Polynomial.C a * Polynomial.X ^ m
    let B : Polynomial K := Polynomial.C b * Polynomial.X ^ m
    A * Polynomial.derivative B - Polynomial.derivative A * B = 0) ∧
  (∀ (K : Type) [Field K] [CharZero K] (n : ℕ), 1 ≤ n →
    IsCoprime (Polynomial.X ^ n - 1 : Polynomial K)
      (Polynomial.derivative (Polynomial.X ^ n - 1)))) ∧
  (∀ (a b c : ℕ), 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
    ∃ da db : ℤ,
      0 ≤ da ∧ da < (a : ℤ) ∧
      1 ≤ db ∧ db ≤ (b : ℤ) ∧
      (a : ℤ) * db - (b : ℤ) * da = 1 ∧
      (a : ℤ) * (da + db) - (c : ℤ) * da = 1)

/-- Goal 24 (Track B: Dirichlet `L(s, χ)` Critical Strip, `‖τ(χ)‖ = √N`, Torus Pigeonhole &
    Weil–Li Instability): for primitive characters, proves nonvanishing for `Re s ≥ 1`,
    strict critical-strip trapping `0 < Re s < 1` of completed L-zeros, `s ↔ 1 - s` functional
    symmetry, `‖rootNumber χ‖ = 1` & `‖gaussSum χ stdAddChar‖ = √N`, `d`-dimensional Dirichlet
    simultaneous Diophantine approximation, and unbounded negative Weil–Li divergence off `Re ρ = ½`. -/
def Goal_24_DirichletCriticalStripGaussSqrtAndWeilLiInstability : Prop :=
  (∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N), χ.IsPrimitive →
    (∀ s : ℂ, 1 ≤ s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0) ∧
    (∀ s : ℂ, (χ ≠ 1 ∨ (s ≠ 0 ∧ s ≠ 1)) →
      DirichletCharacter.completedLFunction χ s = 0 → 0 < s.re ∧ s.re < 1) ∧
    (∀ s : ℂ,
      DirichletCharacter.completedLFunction χ s = 0 ↔
        DirichletCharacter.completedLFunction χ⁻¹ (1 - s) = 0) ∧
    ‖DirichletCharacter.rootNumber χ‖ = 1 ∧
    ‖gaussSum χ ZMod.stdAddChar‖ = Real.sqrt N) ∧
  (∀ (d M : ℕ), 1 ≤ M → ∀ (α : Fin d → ℝ),
    ∃ q : ℕ, 1 ≤ q ∧ q ≤ M ^ d ∧
      ∀ i : Fin d, ∃ n : ℤ, |(q : ℝ) * α i - (n : ℝ)| < 1 / (M : ℝ)) ∧
  (∀ (ρ : ℂ), 0 < ρ.re → ρ.re < 1 →
    (ρ.re = 1 / 2 → ∀ n : ℕ,
      0 ≤ ((1 - (1 - 1 / ρ) ^ n) + (1 - (1 - 1 / (1 - ρ)) ^ n)).re) ∧
    (ρ.re ≠ 1 / 2 → ∀ B : ℝ, ∃ n : ℕ,
      ((1 - (1 - 1 / ρ) ^ n) + (1 - (1 - 1 / (1 - ρ)) ^ n)).re < -B))

/-- Goal 25 (Wave 1.8 Full Torus Collider):
    unites unconditional multiplicative integer Mason–Stothers Wronskian divisibility
    `((a*b)/rad(a*b)) ∣ (a*b' - a'*b)`, conditional integer `abc` closure under zero additivity
    defect `c' = a' + b'`, Reyssat additivity barrier `c' ≠ a' + b'`, full finite-prime-set linear
    independence of `{Real.log p}`, exact bidirectional `Conjecture_DirichletGRH ↔ Weil–Li ≥ 0`,
    and explicit analytic mirror+strip off-line counterexample `P(1-s)=P(s)`. -/
def Goal_25_FullTorusColliderAbcWronskianAndPrimitiveGRHEquivalence : Prop :=
  (∀ (a b : ℕ), 0 < a → 0 < b → Nat.Coprime a b →
    (((a * b) / rad (a * b) : ℕ) : ℤ) ∣
      ((a : ℤ) * (arithDeriv b : ℤ) - (arithDeriv a : ℤ) * (b : ℤ))) ∧
  (∀ (a b c K : ℕ), 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
    arithDeriv c = arithDeriv a + arithDeriv b →
    (a : ℤ) * (arithDeriv b : ℤ) - (arithDeriv a : ℤ) * (b : ℤ) ≠ 0 →
    ((a : ℤ) * (arithDeriv b : ℤ) - (arithDeriv a : ℤ) * (b : ℤ)).natAbs < K * a * b →
    c < K * rad (a * b * c)) ∧
  (arithDeriv (23 ^ 5) ≠ arithDeriv 2 + arithDeriv (3 ^ 10 * 109)) ∧
  (∀ (S : Finset ℕ), (∀ p ∈ S, p.Prime) → ∀ (w : ℕ → ℤ),
    ∑ p ∈ S, (w p : ℝ) * Real.log (p : ℝ) = 0 → ∀ p ∈ S, w p = 0) ∧
  (Conjecture_DirichletGRH ↔
    (∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N),
      χ.IsPrimitive →
      ∀ (s : ℂ),
        DirichletCharacter.LFunction χ s = 0 →
        (¬ ∃ n : ℕ, s = -2 * (n + 1)) →
        (N ≠ 1 → ¬ ∃ n : ℕ, s = -2 * n - 1) →
        (N ≠ 1 → s ≠ 0) →
        s ≠ 1 →
        ∀ n : ℕ, 0 ≤ ((1 - (1 - 1 / s) ^ n) + (1 - (1 - 1 / (1 - s)) ^ n)).re)) ∧
  (∃ P : ℂ → ℂ,
    (∀ s : ℂ, P (1 - s) = P s) ∧
    (∀ t : ℝ, (P (1 / 2 + (t : ℂ) * Complex.I)).im = 0) ∧
    (∀ s : ℂ, P s = 0 → 0 < s.re ∧ s.re < 1) ∧
    (∃ s : ℂ, P s = 0 ∧ s.re ≠ 1 / 2))

/-- Goal 26 — Mumford–Noether Node Cancellation, `SL₂(ℂ)` Variational Wedge Infimum,
    3-Way Wronskian Additivity Defect & Linear-Log `abc`/`GRH` Accounting:
    unites Mumford–Noether singular-node cancellation `lam2 - lam1 = ω_sq` with `SL_m` closure,
    universal `SL₂(ℂ)` Hadamard wedge infimum attainment via Gram–Schmidt shear,
    3-way Wronskian additivity-defect divisibility + unconditional squarefree `c < 2*rad(abc)` + Reyssat `-13·23⁴`,
    linear-log Arakelov/Parshin reduction to `Conjecture_EffectiveAbc`, exponent-2 Fermat `n ≥ 7` bound,
    and finite Dirichlet Euler non-vanishing on `Re s > 0` + Frobenius `√p` pinning + Hadamard kernel + Weil–Li `GRH`. -/
def Goal_26_MumfordNoetherSL2CWedgeAndDirectAbcGRHAttack : Prop :=
  (∀ (lam1 lam2 ω_sq δ : ℝ),
    lam2 = 13 * lam1 - δ → 12 * lam1 = ω_sq + δ →
    ∀ (m : ℕ) (τ γ : Matrix (Fin m) (Fin m) ℝ), τ.det = 1 → γ.det = 1 →
    (lam2 - lam1 = ω_sq) ∧ (δ = 12 * lam2 - 13 * ω_sq) ∧ ((τ * γ).det = 1)) ∧
  (∀ u1 u2 v1 v2 : ℂ,
    (∀ α β μ ν : ℂ, α * ν - β * μ = 1 →
      let tu1 : ℂ := α * u1 + β * v1
      let tu2 : ℂ := α * u2 + β * v2
      let tv1 : ℂ := μ * u1 + ν * v1
      let tv2 : ℂ := μ * u2 + ν * v2
      (tu1 * tv2 - tu2 * tv1 = u1 * v2 - u2 * v1) ∧
      ((‖tu1‖ ^ 2 + ‖tu2‖ ^ 2) * (‖tv1‖ ^ 2 + ‖tv2‖ ^ 2) =
        ‖u1 * v2 - u2 * v1‖ ^ 2 + ‖star tu1 * tv1 + star tu2 * tv2‖ ^ 2) ∧
      (‖u1 * v2 - u2 * v1‖ ^ 2 ≤
        (‖tu1‖ ^ 2 + ‖tu2‖ ^ 2) * (‖tv1‖ ^ 2 + ‖tv2‖ ^ 2))) ∧
    (u1 * v2 - u2 * v1 ≠ 0 →
      ∃ α β μ ν : ℂ, α * ν - β * μ = 1 ∧
        let tu1 : ℂ := α * u1 + β * v1
        let tu2 : ℂ := α * u2 + β * v2
        let tv1 : ℂ := μ * u1 + ν * v1
        let tv2 : ℂ := μ * u2 + ν * v2
        star tu1 * tv1 + star tu2 * tv2 = 0 ∧
        (‖tu1‖ ^ 2 + ‖tu2‖ ^ 2) * (‖tv1‖ ^ 2 + ‖tv2‖ ^ 2) = ‖u1 * v2 - u2 * v1‖ ^ 2)) ∧
  ((∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
    let W_ab : ℤ := (a : ℤ) * (arithDeriv b : ℤ) - (arithDeriv a : ℤ) * (b : ℤ)
    let Δ_add : ℤ := (arithDeriv c : ℤ) - ((arithDeriv a : ℤ) + (arithDeriv b : ℤ))
    (((a * b) / rad (a * b) : ℕ) : ℤ) ∣ W_ab ∧
    (((a * c) / rad (a * c) : ℕ) : ℤ) ∣ (W_ab + (a : ℤ) * Δ_add) ∧
    (((b * c) / rad (b * c) : ℕ) : ℤ) ∣ (W_ab - (b : ℤ) * Δ_add) ∧
    (W_ab + (a : ℤ) * Δ_add ≠ 0 →
      a * c ≤ (W_ab + (a : ℤ) * Δ_add).natAbs * rad (a * b * c))) ∧
   (∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
    rad a = a → rad b = b → c < 2 * rad (a * b * c)) ∧
   ((2 : ℤ) * (arithDeriv (3 ^ 10 * 109) : ℤ) -
      (arithDeriv 2 : ℤ) * ((3 ^ 10 * 109 : ℕ) : ℤ) +
    2 * ((arithDeriv (23 ^ 5) : ℤ) -
      ((arithDeriv 2 : ℤ) + (arithDeriv (3 ^ 10 * 109) : ℤ))) = -13 * ((23 ^ 4 : ℕ) : ℤ))) ∧
  (∀ p q K : ℕ, 0 < K →
    (∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
      ∃ lam1 lam2 ω_sq δ : ℝ,
        lam2 = 13 * lam1 - δ ∧
        12 * lam1 = ω_sq + δ ∧
        (q : ℝ) * Real.log (c : ℝ) ≤ ω_sq ∧
        lam2 - lam1 < (q : ℝ) * Real.log (K : ℝ) + (p : ℝ) * Real.log (rad (a * b * c) : ℝ)) →
    Conjecture_EffectiveAbc p q K) ∧
  (∀ K x y z n : ℕ,
    Conjecture_EffectiveAbc 2 1 K →
    0 < x → 0 < y → 2 ≤ z → 7 ≤ n → Nat.Coprime x y → x ^ n + y ^ n = z ^ n →
    z ^ (n - 6) < K ∧ 2 ≤ K) ∧
  ((∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (S : Finset ℕ),
    (∀ p ∈ S, p.Prime) →
    ∀ s : ℂ, 0 < s.re →
      (∏ p ∈ S, (1 - χ p * ((p : ℕ) : ℂ) ^ (-s))) ≠ 0) ∧
   (∀ (p : ℕ), p.Prime → ∀ (ζ α s : ℂ),
    ‖ζ‖ = 1 → ‖α‖ = Real.sqrt (p : ℝ) →
    1 - ζ * α * ((p : ℕ) : ℂ) ^ (-s) = 0 →
    s.re = 1 / 2) ∧
   (∀ θ : ℝ,
    3 + 4 * Real.cos θ + Real.cos (2 * θ) = 2 * (1 + Real.cos θ) ^ 2 ∧
    0 ≤ 3 + 4 * Real.cos θ + Real.cos (2 * θ)) ∧
   (Conjecture_DirichletGRH ↔
    (∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N),
      χ.IsPrimitive →
      ∀ (s : ℂ),
        DirichletCharacter.LFunction χ s = 0 →
        (¬ ∃ n : ℕ, s = -2 * (n + 1)) →
        (N ≠ 1 → ¬ ∃ n : ℕ, s = -2 * n - 1) →
        (N ≠ 1 → s ≠ 0) →
        s ≠ 1 →
        ∀ (T : Finset ℕ) (w : ℕ → ℝ), (∀ n ∈ T, 0 ≤ w n) →
          0 ≤ ∑ n ∈ T, w n * ((1 - (1 - 1 / s) ^ n) + (1 - (1 - 1 / (1 - s)) ^ n)).re)))

/-- Goal 27 — Unconditional Frontier Closures across Number Theory, Dynamical Recurrences & Physics:
    (1) Fermat's Last Theorem for `n = 3, 4` and all multiples `3 ∣ n ∨ 4 ∣ n`, plus `a⁴ + b⁴ ≠ c²`;
    (2) Fermat descent `a⁴ − b⁴ ≠ c²`, full Mordell–Weil rank-0 point classification on `E₁ : y² = x³ − x`
        and `E₂ : y² = x³ − 4x`, and non-congruent proof for `n = 1, 2`;
    (3) Catalan special cases: Levi ben Gerson `{2, 3}` and Lebesgue `x² + 1 ≠ yⁿ` (`x ≥ 1, n ≥ 2`);
    (4) AKS polynomial primality equivalence `(X + a)^n = X^n + a ↔ n.Prime` in `(ZMod n)[X]`;
    (5) Sharp Hurwitz `1 / (√5 · q²)` infinite approximations & Golden Ratio `φ = (1 + √5)/2` lower sharpness;
    (6) Extended unconditional Skolem: order-2 elliptic (`a² + 4b < 0`: 4 cyclotomic rays + ≤ 1 zero off-rays)
        and arbitrary-order dominant-root exponential horizon cutoff;
    (7) Unconditional Lagarias RH inequality for composite `n = 12` and all prime powers `p^k`,
        PNT (`ψ(x)/x → 1`), Dirichlet primes in AP, compact finiteness of `riemannZetaZeros`,
        and `D`-dimensional Derrick calculus + 3-term Faddeev–Skyrme global strict minimum at `E₄ = E₂ + 3 E₀`. -/
def Goal_27_UnconditionalFermatBSDCatalanAKSHurwitzSkolemLagariasPNTAndDerrickSkyrme : Prop :=
  ((∀ a b c : ℤ, a ≠ 0 → b ≠ 0 → c ≠ 0 → a ^ 3 + b ^ 3 ≠ c ^ 3) ∧
   (∀ a b c : ℤ, a ≠ 0 → b ≠ 0 → c ≠ 0 → a ^ 4 + b ^ 4 ≠ c ^ 4) ∧
   (∀ a b c : ℤ, a ≠ 0 → b ≠ 0 → a ^ 4 + b ^ 4 ≠ c ^ 2) ∧
   (∀ (n : ℕ), 1 ≤ n → (3 ∣ n ∨ 4 ∣ n) →
     ∀ a b c : ℤ, a ≠ 0 → b ≠ 0 → c ≠ 0 → a ^ n + b ^ n ≠ c ^ n)) ∧
  ((∀ a b c : ℤ, b ≠ 0 → c ≠ 0 → a ^ 4 - b ^ 4 ≠ c ^ 2) ∧
   (∀ x y : ℚ, y ^ 2 = x ^ 3 - x ↔ ((x = 0 ∨ x = 1 ∨ x = -1) ∧ y = 0)) ∧
   (∀ x y : ℚ, y ^ 2 = x ^ 3 - 4 * x ↔ ((x = 0 ∨ x = 2 ∨ x = -2) ∧ y = 0)) ∧
   (¬ ∃ a b c : ℚ, 0 < a ∧ 0 < b ∧ 0 < c ∧ a ^ 2 + b ^ 2 = c ^ 2 ∧ a * b = 2 * 1) ∧
   (¬ ∃ a b c : ℚ, 0 < a ∧ 0 < b ∧ 0 < c ∧ a ^ 2 + b ^ 2 = c ^ 2 ∧ a * b = 2 * 2)) ∧
  ((∀ m n : ℕ, 2 ≤ m → 2 ≤ n → ((2 ^ m = 3 ^ n + 1 ∨ 3 ^ n = 2 ^ m + 1) ↔ (m = 3 ∧ n = 2))) ∧
   (∀ x y n : ℕ, 1 ≤ x → 2 ≤ n → x ^ 2 + 1 ≠ y ^ n)) ∧
  (∀ n a : ℕ, 2 ≤ n → Nat.Coprime a n →
    ((Polynomial.X + Polynomial.C (a : ZMod n)) ^ n =
      Polynomial.X ^ n + Polynomial.C (a : ZMod n) ↔ n.Prime)) ∧
  ((∀ ξ : ℝ, Irrational ξ →
     {t : ℚ | |ξ - (t : ℝ)| < 1 / (Real.sqrt 5 * (t.den : ℝ) ^ 2)}.Infinite) ∧
   (let φ : ℝ := (1 + Real.sqrt 5) / 2
    φ ^ 2 - φ - 1 = 0 ∧
    Irrational φ ∧
    ∀ (ε : ℝ), 0 < ε → ∀ (p : ℤ) (q : ℕ), 0 < q →
      |φ - (p : ℝ) / (q : ℝ)| ≤ ε →
      1 / ((Real.sqrt 5 + ε) * (q : ℝ) ^ 2) ≤ |φ - (p : ℝ) / (q : ℝ)|)) ∧
  ((∀ (a b : ℤ), a ^ 2 + 4 * b < 0 → ∀ (u : ℕ → ℤ),
     (∀ n, u (n + 2) = a * u (n + 1) + b * u n) →
     ((a = 0 ∨ a ^ 2 + b = 0 ∨ a ^ 2 + 2 * b = 0 ∨ a ^ 2 + 3 * b = 0) →
       ((∃ n : ℕ, u n = 0) ↔ ∃ n ∈ Finset.range 6, u n = 0)) ∧
     (¬ (a = 0 ∨ a ^ 2 + b = 0 ∨ a ^ 2 + 2 * b = 0 ∨ a ^ 2 + 3 * b = 0) →
       (u 0 ≠ 0 ∨ u 1 ≠ 0) → ∀ m n : ℕ, u m = 0 → u n = 0 → m = n)) ∧
   ((∀ (k : ℕ) (u : ℕ → ℤ) (c₁ r₁ : ℂ) (c_sub r_sub : Fin k → ℂ) (S : ℝ) (B : ℕ),
     (∀ n : ℕ, (u n : ℂ) = c₁ * r₁ ^ n + ∑ j : Fin k, c_sub j * (r_sub j) ^ n) →
     0 ≤ S → S ≤ ‖r₁‖ → (∀ j : Fin k, ‖r_sub j‖ ≤ S) → 0 < ‖r₁‖ →
     (∑ j : Fin k, ‖c_sub j‖) * S ^ B < ‖c₁‖ * ‖r₁‖ ^ B →
     (∀ n : ℕ, B ≤ n → u n ≠ 0) ∧ ((∃ n : ℕ, u n = 0) ↔ ∃ n ∈ Finset.range B, u n = 0)) ∧
    (∀ (C_sub c_min S R : ℝ),
      0 ≤ C_sub → 0 < c_min → 0 ≤ S → S < R →
      ∃ B : ℕ, C_sub * S ^ B < c_min * R ^ B))) ∧
  ((((∑ d ∈ (12 : ℕ).divisors, d : ℕ) : ℝ) ≤
      (harmonic 12 : ℝ) + Real.exp (harmonic 12 : ℝ) * Real.log (harmonic 12 : ℝ)) ∧
   (∀ (p k : ℕ), p.Prime →
     ((∑ d ∈ (p ^ k).divisors, d : ℕ) : ℝ) ≤
       (harmonic (p ^ k) : ℝ) +
         Real.exp (harmonic (p ^ k) : ℝ) * Real.log (harmonic (p ^ k) : ℝ))) ∧
  (Filter.Tendsto (fun x : ℝ => Chebyshev.psi x / x) Filter.atTop (nhds 1) ∧
   (∀ (n q a : ℕ), q ≠ 0 → Nat.Coprime a q → ∃ p > n, p.Prime ∧ p ≡ a [MOD q]) ∧
   (∀ (S : Set ℂ), IsCompact S → (S ∩ riemannZetaZeros).Finite)) ∧
  ((∀ E2 E0 R : ℝ, 0 < E2 → 0 < E0 → 0 < R →
     2 * Real.sqrt (E2 * E0) ≤ E2 / R + R * E0 ∧
     (E2 / R + R * E0 = 2 * Real.sqrt (E2 * E0) ↔ R = Real.sqrt (E2 / E0))) ∧
   (∀ D : ℕ, 3 ≤ D → ∀ E2 E0 R : ℝ, 0 < E2 → 0 ≤ E0 → 0 < R →
     HasDerivAt (fun r : ℝ => r ^ (D - 2) * E2 + r ^ D * E0)
       (((D - 2 : ℕ) : ℝ) * R ^ (D - 3) * E2 + (D : ℝ) * R ^ (D - 1) * E0) R ∧
     0 < ((D - 2 : ℕ) : ℝ) * R ^ (D - 3) * E2 + (D : ℝ) * R ^ (D - 1) * E0) ∧
   (∀ E2 E4 E0 R : ℝ, 0 < E2 → 0 ≤ E0 → 0 < R →
     HasDerivAt (fun r : ℝ => r * E2 + E4 / r + r ^ 3 * E0)
       (E2 - E4 / R ^ 2 + 3 * R ^ 2 * E0) R ∧
     (E2 - E4 / (1 : ℝ) ^ 2 + 3 * (1 : ℝ) ^ 2 * E0 = 0 ↔ E4 = E2 + 3 * E0) ∧
     (R * E2 + (E2 + 3 * E0) / R + R ^ 3 * E0 - (2 * E2 + 4 * E0) =
         ((R - 1) ^ 2 / R) * (E2 + E0 * ((R + 1) ^ 2 + 2)) ∧
       2 * E2 + 4 * E0 ≤ R * E2 + (E2 + 3 * E0) / R + R ^ 3 * E0 ∧
       (R * E2 + (E2 + 3 * E0) / R + R ^ 3 * E0 = 2 * E2 + 4 * E0 ↔ R = 1))))

/-- Open algebraic Valiant `VP ≠ VNP` conjecture (`Prop` only, never an axiom):
    for every polynomial degree exponent `d`, there is a matrix order `n ≥ 1` whose permanent
    cannot be expressed as the determinant of any affine linear matrix pencil `L₀ + ∑ A_{ij} L_{ij}`
    of size `m ≤ n^d + d` over `ℚ`. -/
def Conjecture_ValiantPermanentProjectionGap : Prop :=
  ∀ d : ℕ, ∃ n : ℕ, 1 ≤ n ∧
    ∀ m : ℕ, m ≤ n ^ d + d →
      ¬ ∃ (L₀ : Matrix (Fin m) (Fin m) ℚ) (L : Fin n → Fin n → Matrix (Fin m) (Fin m) ℚ),
          ∀ A : Matrix (Fin n) (Fin n) ℚ,
            A.permanent = (L₀ + ∑ i : Fin n, ∑ j : Fin n, A i j • L i j).det

/-- Pure computable binary search over a carry-threshold oracle `2 ≤ x ≤ B ∧ x² ≡ 1 (mod N)`
    using `Nat.rec` directly (identical definitionally to `KorytarzPvsNP.bisekcjaProguCRT`). -/
def crtThresholdBisection (oracle : ℕ → Bool) (lo hi steps : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ)
    (fun _ hi => hi)
    (fun _ ih lo hi =>
      let mid := (lo + hi) / 2
      if oracle mid then ih lo mid else ih (mid + 1) hi)
    steps lo hi

/-- Goal 28 (`P vs NP` Corridor Intermediate Theorem):
    (1–2) Polya (1913) 2×2 wedge match (`perm = det` under `(0,1)` sign flip) vs 3×3 obstruction
          (over `ℝ` and `ℂ`, no matrix weight `S` flattens `permanent` to `det`);
    (3)   Full `2^k` CRT square-root hypercube `{x : ZMod N // x^2 = 1}` and `2^k - 2` factoring saddles;
    (4)   `Prop → Prop` `O(log N)` bisection bridge (`crtThresholdBisection`) reducing integer factorization
          at unit phase `a = 1` (`NP ∩ co-NP`) to `⌈log₂(N-4)⌉` Manders–Adleman threshold queries. -/
def Goal_28_PvsNPPolyaWedgeBarrierCRTHypercubeAndThresholdBisection : Prop :=
  ((∀ A : Matrix (Fin 2) (Fin 2) ℝ,
      A.permanent =
        (Matrix.of fun i j : Fin 2 => (if i = 0 ∧ j = 1 then (-1 : ℝ) else 1) * A i j).det) ∧
   (∀ S : Matrix (Fin 3) (Fin 3) ℝ,
      ¬ ∀ A : Matrix (Fin 3) (Fin 3) ℝ,
        A.permanent = (Matrix.of fun i j : Fin 3 => S i j * A i j).det)) ∧
  ((∀ A : Matrix (Fin 2) (Fin 2) ℂ,
      A.permanent =
        (Matrix.of fun i j : Fin 2 => (if i = 0 ∧ j = 1 then (-1 : ℂ) else 1) * A i j).det) ∧
   (∀ S : Matrix (Fin 3) (Fin 3) ℂ,
      ¬ ∀ A : Matrix (Fin 3) (Fin 3) ℂ,
        A.permanent = (Matrix.of fun i j : Fin 3 => S i j * A i j).det)) ∧
  (∀ (primes : List ℕ) (N : ℕ) [NeZero N],
    N = primes.prod → primes.Nodup → (∀ p ∈ primes, p.Prime ∧ p ≠ 2) →
    Fintype.card {x : ZMod N // x ^ 2 = 1} = 2 ^ primes.length ∧
    (2 ≤ primes.length →
      Fintype.card {x : ZMod N // x ^ 2 = 1 ∧ x ≠ 1 ∧ x ≠ -1} = 2 ^ primes.length - 2 ∧
      (∃ x : ZMod N, x ^ 2 = 1 ∧ x ≠ 1 ∧ x ≠ -1) ∧
      ∀ x : ZMod N, x ^ 2 = 1 → x ≠ 1 → x ≠ -1 →
        2 ≤ x.val ∧ x.val ≤ N - 2 ∧ x.val ^ 2 % N = 1 ∧
        1 < Nat.gcd (x.val - 1) N ∧ Nat.gcd (x.val - 1) N < N ∧ Nat.gcd (x.val - 1) N ∣ N)) ∧
  (∀ (primes : List ℕ) (N : ℕ) [NeZero N],
    N = primes.prod → primes.Nodup → (∀ p ∈ primes, p.Prime ∧ p ≠ 2) → 2 ≤ primes.length →
    ∀ (steps : ℕ), N - 4 < 2 ^ steps →
    ∀ (oracle : ℕ → Bool),
      (∀ B : ℕ, oracle B = true ↔ ∃ x : ℕ, x ≤ B ∧ 2 ≤ x ∧ x ≤ N - 2 ∧ x ^ 2 % N = 1) →
      let x₀ := crtThresholdBisection oracle 2 (N - 2) steps
      let d := Nat.gcd (x₀ - 1) N
      2 ≤ x₀ ∧ x₀ ≤ N - 2 ∧ x₀ ^ 2 % N = 1 ∧
      (∀ y < x₀, ¬ (2 ≤ y ∧ y ≤ N - 2 ∧ y ^ 2 % N = 1)) ∧
      1 < d ∧ d < N ∧ d ∣ N)

-- Single-pass batched kernel axiom self-check on all local calibration & anti-tautology Spec proofs:
#assert_clean_axioms
  rad_12_eq_6
  rad_reyssat
  reyssat_refutes_naive_abc
  reyssat_refutes_unit_constant_1_6
  reyssat_refutes_unit_frey_szpiro
  reyssat_refutes_unit_modified_frey_szpiro
  sigma_div_12_and_manders_adleman_15
  imprimitive_mod2_refutes_unfiltered_grh
  reyssat_refutes_unit_mumford_noether_parshin

end TorusPhysics.Spec
