# PCU II · Reproducible examples and control

Run these scripts with Python 3.10 or later, without optimization.

```sh
python3 research/pcu-ii/check_examples.py
python3 research/pcu-ii/two_axis_control.py
```

The [paper](https://torusphysics.com/papers/pcu-ii.html) classifies readouts under stated invariants. The first script checks sample spinor trajectories, exact rational volume identities and finite counter horizons. Its sample counts are separate from the NumPy test suite. For the universal results see the [Lean catalogue](https://torusphysics.com/proof-catalog.html).

The second script is a control with a different rule. The first three steps use one axis (X, X, X) or an externally supplied alternation (X, Z, X). At the rational parameter 1/2 the first determinant vanishes and the second is −6193152/9765625, with the indicated order of rows. The alternating sequence requires an extra axis and a choice of step, for instance a bit of state. It illustrates how a nonzero affine volume can depend on extra input. Neither sequence establishes the dimension of physical space.
