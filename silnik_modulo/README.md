# `silnik_modulo` — 3-Layer Geometry & Physics Engine (`25/25` PASS)

Pure Python + NumPy executable companion to the Lean 4 formal core ([`../LekcjaModulo/`](../LekcjaModulo/)).

## Modules / Moduły
- `warstwa_a_obiegi.py` — Layer A: 3D solenoid embedding, Mandelbrot cardioid $z\mapsto z^2+c(\vartheta)$, carry-free CRT (`WiezaCRT`), discrete torus FFT/Weyl atlas (`AtlasDzialan`).
- `warstwa_b_relatywistyczna.py` — Layer B: covariant 2nd-order phase wave engine, reversible Verlet integrator, 1D lattice Dirac spinor, B$\to$C GPE reduction, 3D Skyrme scaling, exponential clock metric (`+4.63%` BH shadow excess), Painlevé–Gullstrand cones, cosmological redshift.
- `warstwa_c_t3_gpe.py` — Layer C: coupled $SU(2)$ Manakov + dynamic 3D Kogut–Susskind $U(1)$ Maxwell lattice (`Gauss` conservation), passive outflow boundary, $S^3\to S^2$ Hopf map, $SL(2,\mathbb{C})$ Hermitian sky/qubit action.
- `atomy_mendelejew.py` — Fock stereographic map $\mathbb{R}^3 \to S^3$, hyperspherical harmonics, and Madelung $(n+l, n)$ Mendeleev table (`Z = 1..118`).

## Run Tests / Uruchomienie Testów

```bash
PYTHONPATH=. pytest -q silnik_modulo/tests
```
