# M12.2 | Coupled three-dimensional step

This directory contains the instruments for a proposed implementation check. The [FFT solver](../m12/m12.py) uses the [canonical M12 equations](https://github.com/openwave-labs/openwave/blob/596c3fcc249c24208e6df2a335a1bb92b0772ad7/openwave/xperiments/m12_torphy/research/m12_theory_canonical.md). The lattice, coupling, Maxwell term and initial fields are supplied. This comparison awards no physical score.

## Reproduce the development pair

Use an unoptimized CPython 3.12.16 with NumPy 2.3.5 on a little-endian binary64 CPU. From the repository root, choose a **new output directory outside this checkout**. The first command checks both source inventories without importing the solver. The second runs the D4 and D5 rehearsal only.

```sh
python3 -IB openwave/m12_2/prepare.py inventory
python3 -IB openwave/m12_2/reproduce.py ../m12-design
```

All calculations are offline. The launcher limits numerical libraries to one thread. It preserves failed jobs, creates fresh directories only and refuses to replace a previous run. For just the six ordinary FFT histories, see the [standalone instructions](../m12/README.md).

The recorded environment was Darwin 22.6.0 on x86_64 with Accelerate. The numerical decision is in `analysis/verdict.json` in the output directory. Separately, the final replay check requires exact equality of the summaries, independent audit maxima and 38 NPZ hashes with [the development record](design.json). A library or hardware change may spoil byte equality despite satisfying the numerical tolerances. The stricter replay check exits nonzero on any difference. Keep the two conclusions separate.

## What was measured before submission

D4 and D5 use grids of 4 × 5 × 6 and 5 × 6 × 7. Both use the same three step sizes as the proposed primary comparison. At each level the candidate and two Taylor series restart from the same integers. They save all states through time 0.15. The reader also checks every stage of the first ordinary step and both magnetic impulses separately.

| Design case | Largest state difference against Taylor 12 | BS endpoint difference from clean | BS first impulse error |
| --- | ---: | ---: | ---: |
| D4 | 2.857611408887128e-15 | 2.7755575615628914e-17 | 0.026940307617187506 |
| D5 | 3.975083927255509e-15 | 5.551115123125783e-17 | 0.02693847656249999 |

Both design cases passed the specified numerical criteria. Seven deliberate faults were observed on each case. In the BS control the two magnetic kicks have factors 0.5 and 1.5. Their errors cancel at the endpoint in exact arithmetic, so an endpoint-only comparison misses a real error in the first kick. Reversing both signs is a separate control. The rules require a signed check in addition to the size of its error.

The spectral check covered 237 arrays per case using Hermitian diagonalization and eight-node Gaussian quadrature. Its largest absolute discrepancies were 2.97e-15 and 4.05e-15. It is an additional audit with a common floating-point library. The design check cannot establish a primary result or verify a physical prediction.

## How to inspect and challenge the calculation

| Part | Source and responsibility |
| --- | --- |
| Input | [660 static rows](protocol/03_INPUTS.csv) and [integer construction](protocol/04_INPUTS.py) with independent case digests. Reading the table involves no time evolution. |
| Candidate | [Normal step](../m12/m12.py#L106-L130), [driver and snapshots](src/candidate.py) and [exact control edits](src/build_variants.py). The workspace retains every diff and a source hash per arm. |
| Reference | [Taylor coefficients and integrated current](src/taylor.py) use direct shifts, without FFT or prefix sums. Degrees 12 and 16 share one algorithm. |
| Evidence | [Format](src/FORMAT.md), [collection and sealing](src/run.py), [integrity checks](src/integrity.py) and [incomplete evidence](src/partial.py). Load numeric arrays with `allow_pickle=False`. |
| Decision | [Saved-field measurements](src/measure.py), [challenge receipts](src/grade.py), [decision rules](protocol/05_VERDICT.py), [synthetic cases](protocol/06_TEST_DECISIONS.py) and [rule mutations](protocol/07_TEST_MUTATIONS.py). |
| Independent check | [Spectral audit](src/audit_eigen.py) and [additional witnesses](src/witnesses.py). |

The design work used separate AI-assisted implementation contexts. The Taylor implementation began from the equations, the storage contract and D inputs before target arrays existed. Its author did not receive the FFT code. The reader used the protocol and decision rules. The spectral check used a third numerical route. These roles shared a machine and NumPy. They do not constitute an independent laboratory replication. Before execution, review strengthened retention of interrupted traces, partial evidence and per-edit logs. It also corrected the comparison of the first BS endpoint in incomplete records.

The registration version selects the case pair explicitly, restores the full four-label **synthetic** rule tests and records the source inventory for each phase. The equation code, decisive thresholds, control edits and D input bytes are unchanged. The static recipe file differs from the development copy only by removal of a final blank line. The earlier rehearsal is represented by its measured summaries and digests. Arrays, job logs and private development files are excluded from this checkout.

## Separation of the primary pair

The [two source pins](source_pins.json) identify the exact generated files, including the solver, inputs, reader, patches and decision rules. Inventory construction computes both byte lists in memory without evaluating either initial state. Only the two selected CSV files are used for evolution. Both workspaces carry the complete static table for recipe and decision tests.

C4 and C5 are reserved. A primary run requires the pinned code to be public and the OpenWave registration to have landed. The author records the accepted commit separately. The offline staging option `--accepted-at` records that identifier and checks its format. The driver binds it to the collection record and rechecks it before and after the comparison. Neither program can verify GitHub acceptance. The design replay has no option for a primary run. The primary plan omits the extra standalone repeat. All prospective outcomes, including failures, belong in a later record.
