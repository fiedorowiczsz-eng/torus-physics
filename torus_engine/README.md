# `torus_engine` — 3-Layer Geometry & Physics Engine (`67/67` PASS)

Pure Python + NumPy executable companion to the Lean 4 formal core ([`../lean4/`](../lean4/)).

## Modules
- `layer_a_windings.py` — Layer A: 3D solenoid embedding, Mandelbrot cardioid $z\mapsto z^2+c(\vartheta)$, carry-free CRT (`WiezaCRT`), discrete torus FFT/Weyl atlas (`AtlasDzialan`).
- `layer_b_relativistic.py` implements the [1D ring](https://torusphysics.com/ring.html) with fixed U(1) links, velocity Verlet, and separate free linear, Dirac and static scaling checks.
- `layer_c_t3_gpe.py` contains separate three-dimensional constructions. The repository does not establish a coupled Manakov–Maxwell reduction from the ring.
- `pcu_ii.py` provides an explicit alternative F and a reversible counter with supplied memory. [PCU II](https://torusphysics.com/papers/pcu-ii.html) records the assumptions.
- `atoms_mendeleev.py` — Fock stereographic map $\mathbb{R}^3 \to S^3$, hyperspherical harmonics, and Madelung $(n+l, n)$ Mendeleev table (`Z = 1..118`).
- `lab_abc_grh.py` — Two-track frontier laboratory: extremal coprime `abc` triples, bounded Bézout torus wedges, odd-prime LTE towers, Mumford–Noether `SL₂(ℂ)` wedge infimum, 3-way Wronskian defect `-13·23⁴`, finite Euler `Re>0`, Hadamard kernel, `|τ(χ)| = √N`, `M^d` phase return, and 4-tuple Weil–Li off-line instability.
- `primordial_creation_unit.py` — Operational companion to `PrimordialOscillatorSelfSimulation.lean`: 4-line Cayley quadrature rule, 3+1D proper time `τ² = 4|Ω|²`, `odplyw` reference-clock readout, and 4-level (`L0..L3`) nested self-simulation (`~5.5e-14` S³ drift).
- `run_8_part_demo.py` — End-to-end 8-part simulation demo.

## Run Tests

```bash
PYTHONPATH=. python3 -m pytest -q torus_engine/tests
```
