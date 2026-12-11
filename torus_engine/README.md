# `torus_engine` — 3-Layer Geometry & Physics Engine (`52/52` PASS)

Pure Python + NumPy executable companion to the Lean 4 formal core ([`../lean4/`](../lean4/)).

## Modules
- `layer_a_windings.py` — Layer A: 3D solenoid embedding, Mandelbrot cardioid $z\mapsto z^2+c(\vartheta)$, carry-free CRT (`WiezaCRT`), discrete torus FFT/Weyl atlas (`AtlasDzialan`).
- `layer_b_relativistic.py` — Layer B: covariant 2nd-order phase engine, reversible Verlet integrator, 1D lattice Dirac spinor, B$\to$C GPE reduction, 3D Skyrme scaling, exponential clock metric (`+4.63%` BH shadow excess), Painlevé–Gullstrand cones, cosmological redshift.
- `layer_c_t3_gpe.py` — Layer C: coupled $SU(2)$ Manakov + dynamic 3D Kogut–Susskind $U(1)$ Maxwell lattice (`Gauss` conservation), passive outflow boundary, $S^3\to S^2$ Hopf map, $SL(2,\mathbb{C})$ Hermitian sky/qubit action.
- `atoms_mendeleev.py` — Fock stereographic map $\mathbb{R}^3 \to S^3$, hyperspherical harmonics, and Madelung $(n+l, n)$ Mendeleev table (`Z = 1..118`).
- `lab_abc_grh.py` — Two-track frontier laboratory: extremal coprime `abc` triples, bounded Bézout torus wedges, odd-prime LTE towers, Mumford–Noether `SL₂(ℂ)` wedge infimum, 3-way Wronskian defect `-13·23⁴`, finite Euler `Re>0`, Hadamard kernel, `|τ(χ)| = √N`, `M^d` phase return, and 4-tuple Weil–Li off-line instability.
- `primordial_creation_unit.py` — Operational companion to `PrimordialOscillatorSelfSimulation.lean`: 4-line Cayley quadrature rule, 3+1D proper time `τ² = 4|Ω|²`, `odplyw` reference-clock readout, and 4-level (`L0..L3`) nested self-simulation (`~5.5e-14` S³ drift).
- `run_8_part_demo.py` — End-to-end 8-part simulation demo.

## Run Tests

```bash
PYTHONPATH=. python3 -m pytest -q torus_engine/tests
```
