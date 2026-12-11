# A Unified Quadratic Torus Action Linking Two-Pulse Gravitational-Wave Vacuum Detection, BMV Entanglement, and Core-Regularized Null Tidal Curvature in Lean 4

- **Author:** Szymon Fiedorowicz ([torusphysics.com](https://torusphysics.com))
- **Official PDF (A4):** [`paper3_quantum_gravity_unified_action_lean4.pdf`](paper3_quantum_gravity_unified_action_lean4.pdf)
- **Web Journal Edition:** [Paper 3 HTML](https://torusphysics.com/papers/paper3.html) · [Foundational Paper 0 (PDF)](paper0_primordial_creation_unit.pdf)
- **LaTeX Source:** [`paper3_quantum_gravity_unified_action_lean4.tex`](paper3_quantum_gravity_unified_action_lean4.tex)
- **Verified Lean 4 Artifact:** [`lean4/TorusPhysics/QuantumGravity.lean`](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/TorusPhysics/QuantumGravity.lean) (`14` modules, including [`UnifiedActionBridge.lean`](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/TorusPhysics/QuantumGravity/UnifiedActionBridge.lean), [`CoreRegularization.lean`](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/TorusPhysics/QuantumGravity/CoreRegularization.lean), [`TidalDetector.lean`](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/TorusPhysics/QuantumGravity/TidalDetector.lean), [`SupportedMasses.lean`](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/TorusPhysics/QuantumGravity/SupportedMasses.lean), and [`TidalCurvature.lean`](https://github.com/fiedorowiczsz-eng/torus-physics/blob/main/lean4/TorusPhysics/QuantumGravity/TidalCurvature.lean))
- **Dual-Kernel Audit:** `{propext, Classical.choice, Quot.sound}` only (`0 sorryAx`, `131` public QG theorems / `100` definitions across `45,455` declarations checked by Rust `nanoda`, plus `1,698` constants replayed by C++ `SafeVerify`)

## Abstract

Weak-field semiclassical gravity models often treat Newtonian source coupling ($G$), linearized transverse-traceless (TT) vacuum strain fluctuations ($\kappa$), and interior core cutoffs as separate inputs. Working constructively in Lean 4 (`v4.37.0-rc1` + `Mathlib`, `0 sorryAx`), we close both gaps across a `14`-module Quantum Gravity sector in two ways. First (`UnifiedActionBridge.lean`), starting from a single quadratic Torus phase-strain stiffness parameter $\mathcal{K} > 0$, we prove that the isotropic weak-field static sector uniquely fixes Newton's constant $G(\mathcal{K}, c) = c^4/(64\pi\mathcal{K})$, while the TT spatial Frobenius polarization norm fixes modal mass $\mu_{\text{TT}} = 4\mathcal{K}V/c^2 = c^2 V/(16\pi G)$ and unique oscillator ground-state strain variance $s^2 = 8\pi G\hbar/(c^2 V\omega)$. Eliminating $\mathcal{K}$ binds both the resonant quarter-period ($\tau = \pi/(2\omega)$) two-pulse detector signature—vacuum excitation weight $0$ and de-excitation weight $8\pi G\hbar\omega^3/(c^2 V)$ versus $4\pi G\hbar\omega^3/(c^2 V)$ for any covariance-matched classical stochastic ensemble—and non-separable two-mass BMV clock-gate entanglement (`supported_masses_entangle`) under a single parameter-free gravitational coupling $G$, with a strict equivalence criterion showing any independent matter coupling $G_{\text{alt}} \neq G$ breaks the joint ratio (`decoupled_matter_coupling_breaks_detector_newton_ratio`). Second (`CoreRegularization.lean`), whereas the unregularized static exterior metric $A(r) = e^{-2M/r}$, $R(r) = r e^{M/r}$ suffers an affine-finite tidal curvature blow-up $R(e,k,e,k) = -M^2 E^2/r^4 \to -\infty$ as $r \to 0^+$ (`TidalCurvature.tidal_tendsto_atBot`), we replace $r$ with $s_\ell(r) = \sqrt{r^2 + \ell^2}$ ($\ell > 0$, linked to 3D Skyrme equilibrium $\sqrt{E_4/E_2}$), evaluate the exact 4-index Riemann contraction across all $r \in \mathbb{R}$, prove global radial null completeness on $(-\infty, +\infty)$ and bounded throat curvature $\text{tidal}(0) = E^2(M - \ell)/\ell^3$, and certify two physical regression tests: recovery of $-M^2 E^2/r^4$ as $\ell \to 0^+$ and invariant critical shadow $b_{\text{crit}} = 2eM$ whenever $0 < \ell \le 2M$.

## Main Verified Results (`0 sorryAx`)

1. **Quantum vs Classical Two-Pulse TT Separation (`TidalDetector.two_pulse_transition_weights`, Edge `E132`):**
   - On the invariant Fock domain of all finite superpositions, the unsymmetrized vacuum correlator $\langle R(t) R(u) \rangle = \kappa^2 e^{-i\omega(t-u)}$ yields quarter-period weights $(0, 4\kappa^2)$ vs $(2\kappa^2, 2\kappa^2)$ for every symmetric real stochastic covariance.
2. **BMV Clock-Gate Entanglement Under Exact Bounds (`SupportedMasses.supported_masses_entangle`, Edge `E133`):**
   - When the four-branch Newtonian contrast clears the quadratic exponential-clock budget $|s|\sum \Phi_{ij}^2$ inside $(0, 2\pi)$, the exact state remains normalized and strictly non-separable under arbitrary local branch phases (`¬IsProductAmplitude`), while a finite two-level mediator protocol (`QuantumMediator`) warns against inferring mediator statistics from final-state entanglement without local-coupling isolation.
3. **Single Stiffness $\mathcal{K}$ Unifying $\kappa$ and $G$ (`UnifiedActionBridge.torus_action_unifies_detector_and_bmv`, Edge `E136`):**
   - `newtonG_unique_from_torusStiffness`: $\exists!\, G,\; 64\pi\mathcal{K}G = c^4$.
   - `zeroPointStrain_minimizes_vacuumEnergy`: unique positive scale $s = \sqrt{\hbar/(2\mu_{\text{TT}}\omega)}$ saturating $\frac{1}{2}\hbar\omega$ and $[Q, P] = i\hbar$.
   - `unified_tidalScale_sq`: $\kappa^2 = 2\pi G\hbar\omega^3/(c^2 V)$, eliminating all relative coupling freedom between BMV phase accumulation and TT detector noise.
4. **Core Regularization & Exterior Regression Tests (`CoreRegularization.core_exponential_tidal`, Edge `E135`):**
   - `core_null_geodesic_complete`: smooth affine extension across $r = 0$ on $(-\infty, +\infty)$.
   - `core_exponential_tidal`, `core_tidal_at_zero`, `core_tidal_globally_bounded`: exact closed-form 4-index Riemann contraction everywhere on $\mathbb{R}$, finite throat value $E^2(M-\ell)/\ell^3$, and uniform bound $E^2(M^2 + |M|\ell + \ell^2)/\ell^4$.
   - `core_tidal_tendsto_singular` & `core_critical_impact_eq_2eM`: recovers $-M^2 E^2/r^4$ as $\ell \to 0^+$ and preserves $b_{\text{crit}} = 2eM$ (`+4.63%` EHT shadow ratio) for $0 < \ell \le 2M$.

## Scope & Prior Attribution

All linearized weak-field GR normalizations ($64\pi G$), Bose–Marletto–Vedral entanglement criteria, optical/detector protocols (Parikh–Wilczek–Zahariade), exponential clock-metric forms (Yilmaz 1958; Watt–Misner 1999; Makukov–Mychelkin 2018), and exterior tidal divergence results (Boonserm et al. 2018; Martínez–Nozawa 2021) are cited as classical background. Full nonlinear constraint algebras and backreaction remain outside the present linearized weak-field formalization.

## Reproduction

```bash
python3 research/quantum-gravity/verify_lean.py
./verify.sh
```
