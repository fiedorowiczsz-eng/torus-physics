# Zero-Trust Lean 4 Verification Protocol (`0 sorry`, `0` Custom Axioms)

This repository implements an end-to-end zero-trust formal verification boundary modeled on best practices from the Lean 4 formalization community (3-layer modular transitions `Part1..Part7`, frozen pure-Mathlib specification + anti-tautology witnesses, Six Architectural Safeguards A–F, dynamic isolated-memory C++ kernel replay via `SafeVerify`, and independent Rust kernel verification via `nanoda_lib`).

## 1. Frozen Pure-Mathlib Specification ([`lean4/TorusPhysics/Spec.lean`](lean4/TorusPhysics/Spec.lean))

- **SHA-256 Pin ([`Spec.lean.sha256`](lean4/TorusPhysics/Spec.lean.sha256)):** `80e6231573f7f4ceab64896d3b6632e0df3a6e01737558ef469eb36825761a3f`
- **Import Isolation Rule:** [`Spec.lean`](lean4/TorusPhysics/Spec.lean) imports **ONLY** official `Lean` and `Mathlib.*` modules — **ZERO** imports from `LekcjaModulo`, `LanglandsFirstMainLemma`, `TorusPhysics.Main`, or any proof helper.
- **Category B Hygiene (Safeguard C):** Phenomenological numerical fits (such as `(3/5) q^24 ≈ α_G`, `6π⁵ ≈ m_p/m_e`, Brannen `δ = 2/9`, `3/13` IR, Schwinger, Cabibbo) are **strictly excluded** from `Spec.lean` and tested numerically inside [`torus_engine/`](torus_engine/).

### Five-Layer Architecture of [`Spec.lean`](lean4/TorusPhysics/Spec.lean)
1. **Section 1 — Calibration & Anti-Tautology Unit Tests (`9` theorems, `0 sorry`):**
   - `rad_12_eq_6`, `rad_reyssat` (`rad(2 * 3^10 * 109 * 23^5) = 15042`)
   - `reyssat_refutes_naive_abc` (`¬ NaiveLinearAbc`), `reyssat_refutes_unit_constant_1_6`
   - `reyssat_refutes_unit_frey_szpiro` and `reyssat_refutes_unit_modified_frey_szpiro` (`max(Δ, c₄³) ≤ rad(Δ)^6` refuted)
   - `sigma_div_12_and_manders_adleman_15` (`σ(12) = 28 > 24` refuting naive `σ(n) ≤ 2n`, plus non-trivial CRT root `4^2 ≡ 1 (mod 15)` extracting `gcd(4-1, 15) = 3`)
   - `imprimitive_mod2_refutes_unfiltered_grh` (explicit `N = 2, χ = 1, s = 2πi/log 2` zero refuting unfiltered GRH without `χ.IsPrimitive`, proved directly from Mathlib's `LFunctionTrivChar_eq_mul_riemannZeta`)
   - `reyssat_refutes_unit_mumford_noether_parshin` (Reyssat's triple refutes the naive unit-constant `K=1, p=1, q=1` linear-log Arakelov/Parshin premise in `Goal_26`)
2. **Section 2 — Unconditional Number Theory, Operator & Physical-Model Theorems (`Goals 01–11`, `0 sorry`):**
   - `SL(2,ℤ)` Skolem (`Goal_01`), Mason–Stothers polynomial `abc` (`Goal_02`), Liouville bound (`Goal_03`), infinite empty Mordell family (`Goal_04`), Weil–Li unit circle `S¹` (`Goal_05`), `≥ 50%` subgroup witness density (`Goal_06`), Landau CHSH (`Goal_07`), finite-dim operator Tsirelson SOS (`Goal_08`), full 3D Runge–Lenz `L·A = 0` & Casimir + Pauli `SO(4)` Hydrogen spectrum (`Goal_09`), `SU(2)` symplectic equator `χ = 1/8` (`Goal_10`), and `∃!` PPN `(1,1,1)` + EHT shadow bracket `(0.0462, 0.0464)` (`Goal_11`).
3. **Section 3 — Honest Clay Millennium Corridors (`Goals 15–20`, `0 sorry`, `*Corridor*`):**
   - Yang–Mills Wilson action & area-law mass gap (`Goal_15`), BSD congruent-number bijection & Hasse Euler positivity (`Goal_16`), Navier–Stokes `𝕋³` Poincaré gap & 2D=0 vs 3D vortex stretching (`Goal_17`), Poincaré `S³` Heegaard Clifford torus (`Goal_18`), `P vs NP` CRT quadratic roots & nontrivial factoring (`Goal_19`), and Hodge CM `ℤ[i]` `(1,1)` bidegree decomposition (`Goal_20`).
4. **Section 4 — Canonical Wedge Compaction, Two-Track `abc`/`GRH` Frontier & Unconditional Closures (`Goals 22–28`, `0 sorry`):**
   - `Goal_22` (**Bidirectional Wedge Compaction**, `CompactionCore.lean`): bilinear rigidity of `Ω(u,v) = u₁v₂ − u₂v₁`, flat `ℤ` shadow collapse vs `K[X]`, symplectic/`SU(2)` invariance, Reyssat polynomial-bound refutation, and exact two-way equivalence `ArithmeticWedgePostulate ↔ EffectiveAbc`.
   - `Goal_23` (**Track A Frontier: `abc` Unary-Lift No-Go & Bounded Bézout Wedge**, `UnaryNoGoAndBezoutWedge.lean`): odd-prime LTE tower `p^(k+1) ∥ (1 + x p^k)^p - 1` (`rad = p`), polynomial monomial-lift Wronskian collapse, squarefree characteristic-0 `X^n - 1`, and bounded coprime Bézout neighbors `0 ≤ da < a`, `1 ≤ db ≤ b`, `a·db - b·da = 1`.
   - `Goal_24` (**Track B Frontier: Dirichlet Critical Strip, `‖τ(χ)‖ = √N` & Weil–Li Instability**, `DirichletStripAndWeilLi.lean`): primitive `L(s, χ)` nonvanishing for `Re s ≥ 1`, completed L-zero trapping in `0 < Re s < 1`, `s ↔ 1 - s` symmetry, `‖rootNumber χ‖ = 1` & `‖gaussSum χ stdAddChar‖ = √N`, `M^d` Dirichlet simultaneous approximation, and unbounded negative Weil–Li divergence off `Re ρ = ½`.
   - `Goal_25` (**Full Torus Collider: Arithmetic Wronskian & Primitive GRH Equivalence**, `WronskianAndPrimitiveGRH.lean`): proves unconditional multiplicative integer Mason–Stothers Wronskian divisibility `((a*b)/rad(a*b)) ∣ (a*b' - a'*b)`, conditional integer `abc` closure under `c' = a' + b'`, Reyssat additivity barrier `c' ≠ a' + b'`, linear independence of `{log p}` over arbitrary finite prime sets `S`, exact bidirectional `Conjecture_DirichletGRH ↔ Weil–Li ≥ 0`, and explicit analytic mirror+strip off-line counterexample `P(1-s) = P(s)`.
   - `Goal_26` (**Mumford–Noether Node Cancellation, `SL₂(ℂ)` Variational Wedge Infimum & Linear-Log `abc`/`GRH` Accounting**, `MumfordNoetherAndSL2CWedge.lean`): formalizes singular-node cancellation `lam2 - lam1 = ω_sq` (`SL_m` closure), universal `SL₂(ℂ)` Hadamard wedge infimum attainment `(|tu1|²+|tu2|²)(|tv1|²+|tv2|²) = |W|²` via Gram–Schmidt shear, 3-way Wronskian additivity-defect divisibility + unconditional squarefree `c < 2*rad(abc)` + Reyssat `-13·23⁴`, linear-log Arakelov/Parshin reduction premise to `Conjecture_EffectiveAbc`, exponent-2 Fermat `n ≥ 7` bound `z^(n-6) < K`, and finite Dirichlet Euler non-vanishing on `Re s > 0` + Frobenius `√p` pinning `Re s = ½` + Hadamard kernel `2(1+cos θ)² ≥ 0` + weighted Weil–Li `Conjecture_DirichletGRH`.
   - `Goal_27` (**Unconditional Closures: Fermat `n = 3,4` / BSD Rank-0, Catalan, AKS, Sharp Hurwitz `√5`, Elliptic/Dominant Skolem, Lagarias/PNT & `D`-Dim Derrick–Skyrme**, `TorusPhysics/Branch1_CarryFree/*`, `HurwitzSU3GWAndDerrickSkyrme.lean`): unconditionally proves Fermat (`n = 3, 4`, `3 ∣ n ∨ 4 ∣ n`, `a⁴ ± b⁴ ≠ c²`), Rank-0 rational point classification on `E₁: y²=x³−x` & `E₂: y²=x³−4x` (`n = 1, 2` non-congruent), Levi ben Gerson `(2, 3)` (`3² − 2³ = 1`) & Lebesgue `x² + 1 ≠ yⁿ`, polynomial AKS primality equivalence in `(ℤ/nℤ)[X]`, sharp `1/(√5 q²)` Hurwitz + irrationality & lower sharpness of `φ`, order-2 elliptic 4-ray Skolem & arbitrary-order dominant-root horizon, unconditional Lagarias for `n = 12` & all `p^k`, PNT `ψ(x)/x → 1` & Dirichlet primes in AP + compact zeta-zero finiteness, and `D`-dimensional `HasDerivAt` Derrick scaling with strict global minimum `E_4 = E_2 + 3 E_0` at `λ = 1`.
   - `Goal_28` (**`P vs NP` Wedge vs Permanent Barrier, `2^k` CRT Hypercube & `⌈log₂ N⌉` Bisection Bridge**, `PvsNPWedgeCRTBridge.lean`): unconditionally formalizes Pólya's (1913) `2×2` sign-flip `perm = det` congruence vs `3×3` sign-matrix no-go barrier over `ℝ` and `ℂ`, exact `2^k` CRT square-root hypercube (`N = ∏ p_i`) with `2^k − 2` factoring saddles, and `⌈log₂ N⌉` winding-threshold bisection factoring `N = p·q` from a unit-phase (`a = 1`, `NP ∩ co-NP`) Manders–Adleman threshold oracle alongside explicit open `Conjecture_ValiantPermanentProjectionGap`.
5. **Section 5 — Explicit Open Conjectures (`Conjecture_*`, Never Axioms) & Proved Conditional Dominoes (`Goals 12–14, 21`):**
   - `Conjecture_EffectiveAbc`, `Conjecture_FreyEllipticSzpiro`, `Conjecture_ModifiedFreySzpiro`, `Conjecture_DirichletGRH`, `Conjecture_LagariasRHCriterion`, `Conjecture_ArithmeticWedgePostulate`, `Conjecture_ValiantPermanentProjectionGap`
   - `Goal_12`: Modified Frey–Szpiro `max(Δ, c₄³)` iff `EffectiveAbc`
   - `Goal_13`: `EffectiveAbc` $\Rightarrow$ Fermat (`n ≥ 4`) & Silverman $\infty$ non-Wieferich primes
   - `Goal_14`: `Conjecture_DirichletGRH` $\Rightarrow$ official `Mathlib.RiemannHypothesis`
   - `Goal_21`: Uniform Tijdeman–Catalan from `EffectiveAbc 11 10 K`, Lagarias $\sigma(n)$ corridor, composite `σ(12) > 24` refutation, and unconditional prime-power tower identity `(p-1)σ(p^k) = p^(k+1)-1 ∧ σ(p^k) < 2p^k`.

## 2. Six Architectural Safeguards & Dynamic Kernel Replay ([`SafeVerify.lean`](lean4/narzedzia/SafeVerify.lean))

1. **Safeguard A (No Fake `True → True` Transitions):** [`SafeVerify.lean`](lean4/narzedzia/SafeVerify.lean) runs `checkSafeguardA` via `MetaM.toIO` across all public boundary, corridor, frontier-lab, and physics theorems (`TorusPhysics.Main`, `TorusPhysics.CompactionCore`, and the 12 modular `TorusPhysics.Branch1..3` units extracted from `MilenijneMosty`, `KorytarzPvsNP`, `FizykaStaleZjawiska`, and `LabAbcGRH` including `PastenLocalGlobalWedge`), rejecting any non-dependent explicit `Prop` hypothesis binder dropped without use in the proof term.
2. **Safeguard B (Zero Custom Structures + Zulip-Grade Honest Naming):** `SafeVerify` enforces **0 custom `structure`/`class`/`inductive` declarations** across authored `LekcjaModulo.*` and `TorusPhysics.*` modules, while [`scripts/audit_ssot.py`](scripts/audit_ssot.py) enforces `Conjecture_*` vs `Goal_*` / `*Corridor*` separation (`≥ 9` calibrations, `≥ 28` targets, `≥ 7` explicit conjectures).
3. **Safeguard C (Category B Hygiene & One-Way Umbrella Imports):** Both [`scripts/audit_ssot.py`](scripts/audit_ssot.py) and upstream `straznik_ssot.py` forbid any leaf/submodule under `lean4/LekcjaModulo/` or `lean4/TorusPhysics/` from importing umbrella `LekcjaModulo` or `TorusPhysics`, keep numerical parameter fits out of `Spec.lean`, and validate every graph edge epistemic `typ`.
4. **Safeguard D (Frozen Pure-Mathlib Specification & SHA-256 Pin):** [`Spec.lean`](lean4/TorusPhysics/Spec.lean) may import only `Lean`/`Mathlib.*` modules and is cryptographically pinned against [`Spec.lean.sha256`](lean4/TorusPhysics/Spec.lean.sha256) and mirrored to `docs/Spec.lean`.
5. **Safeguard E (Dynamic Auto-Discovery & Isolated-Memory C++ Kernel Replay):** `SafeVerify` discovers all public `Spec` calibrations (`≥ 9`) and `Goal_*` boundaries (`≥ 28`) paired with `Main`, tracks `_private.*` dependency cones via module index, and runs a single memoized audit pass inside `@[noinline] loadAuditAndExtractCone` before freeing `fullEnv` prior to loading clean `mathlibBaseEnv` for `Lean.Kernel.Environment.replay` (cross-checked externally by Rust `nanoda_lib` over 94,658+ dependent declarations).
6. **Safeguard F (Semantic Label, Equation & Relation Grounding):** Both [`scripts/audit_ssot.py`](scripts/audit_ssot.py) and upstream `straznik_ssot.py` enforce a 5-way semantic relation classifier (`dedukcja`, `warunkowa`, `most_strukturalny`, `model_fizyczny`, `kalibracja_kontrprzyklad`), require verbatim `wypowiedz_lean` parity with `graf-aktualny-lean.json`, and reject ungrounded decimals or functional value claims (e.g. `j(1/5)=0` or `57,6` vs Lean's `148176/25 = 5927.04`).

## 3. Run verification locally

The fast check requires Python 3.10+, pytest, NumPy and Node 22+. It checks the release manifest, the graph, sources, publication links and both MCP implementations offline. It reads the test count from this run. The two optional nanoda commands require leanexport and nanoda_bin on the Lake path after the full build.

SafeVerify audited 5,137 theorem objects across 103 modules. The C++ kernel replayed 2,191 constants in the target closures. Safeguard A checked 423 public theorems. Rust nanoda checked 56,029 declarations in the combined dependency closure of 79 new theorems and 14,706 in the separate Paper 1 run. These sets overlap.

```bash
python3 scripts/verify_nanoda.py
python3 scripts/verify_nanoda.py --paper1
```


```bash
./verify.sh --fast                                                                        # SSOT audit (SHA-256, Safeguards B/C/D/F, 0 sorry) + 67 NumPy pytest
cd lean4 && lake -q --log-level=error build LekcjaModulo TorusPhysics safeverify && lake env .lake/build/bin/safeverify  # Full build & C++ kernel replay
```
