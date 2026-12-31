# TorPhy Solver v2 · candidate

A single C++17 program evolves unit textures with tangent momenta and compact link clocks on a periodic cubic lattice. Every input takes the same five substeps. No external tables, network, GPU, Python or third-party library are needed to run it. The optional interface and smoke test use Python 3.9+ and NumPy.

**M12.3 reservation.** The six files in the inputs directory carry a time-zero authorization only. Keep them out of the executable, reference step and all derivative tests until the public registration and a separate author release. Use only the development commands below for rehearsal. The generic CLI is a numerical tool and cannot identify an authorized input by itself.

## Build and smoke test

The qualification build used Apple clang 14.0.3 on x86_64 macOS and Python 3.12.13 with NumPy 2.4.4. From this directory use the exact flags below with the C++17 filesystem library.

```sh
clang++ -std=c++17 -O2 -ffp-contract=off -fno-fast-math -Wall -Wextra -Wpedantic solver_v2.cpp -o solver_v2
python3 -B smoke.py ./solver_v2
```

On macOS, the quadrature generator, parts of the energy calculation and diagnostic sums use `long double`, normally 80-bit extended precision on x86_64 and binary64 on Apple arm64, so the final bits can vary.

The smoke script uses temporary files, a seeded small fluctuation and a transverse loop on a uniform texture. It checks every field against a separate NumPy calculation for one step. The reference differentiates the scalar Gram energy, forms complex products and uses determinants and fixed Gauss–Legendre integration. An explicit omission test checks sensitivity to the magnetic reaction. Output is a JSON record. Its digests describe the local realization. They may change with the math library, compiler or machine. Use numerical tolerances for cross-platform comparisons.

## Command

```text
solver_v2 n steps h K sector input.bin NEW_DIRECTORY [--control-no-L]
```

- Give the grid side n ≥ 3, a nonnegative step count below INT_MAX, a finite normal time step with 0 < |h| ≤ 0.01, a positive integer output interval K and the signed integer degree expected at launch. Negative h integrates backward. Input and output use the same format, so any saved state can be resumed. The block index limit is 24 n³ ≤ INT_MAX. Memory and cost scale with n³ at fixed local regularity.
- The degree enters only the observed Gauss residual. No field projection, damping, boundary driving, relaxation or state preparation occurs here. The caller must qualify the initial state and check the recorded residuals.
- Leave the last switch off for all physical runs. It is an explicit negative control. It removes the magnetic covectors in the kinetic step, keeps charge transport active and sets `control_no_L` in the receipt. An uncontrolled comparison of two runs with different switches is meaningless.
- Use an existing parent and a fresh output directory. Any exception returns a nonzero exit. Require a zero exit, parseable `complete.json` with the requested parameters, all listed arrays, their lengths and the full schedule. Treat an incomplete directory as evidence of an interrupted attempt. Preserve it and choose a new directory for any authorized retry.

## Wire format

All arrays are C-order little-endian IEEE binary64 without headers. Let M = n³. A state contains exactly 14M scalars in the order below. An index (i,j,k) flattens to (i n + j)n + k.

| Block | Shape | Meaning |
|---|---|---|
| U | (n,n,n,4) | unit quaternion in scalar-first order at the dual site (i,j,k)+(½,½,½) |
| P | (n,n,n,4) | tangent momentum at the same site |
| theta | (3,n,n,n) | real phase lift on outgoing x, y, z links |
| E | (3,n,n,n) | electric coordinate on those links |

At step 0, each multiple of K and the final step, the program writes `state-STEP.bin` and `density-STEP.bin` once each. The latter holds two (n,n,n) arrays in sequence, signed topological density B and positive cell energy. B is averaged over four triangulations. Energy is divided equally between the eight corners of a dual star and the four vertices of a face. Storage per frame excluding logs is 128 n³ bytes. The JSON lines in `frames.jsonl` report totals, degree by quadrature, the maximum absolute Gauss and Bloch residuals at that frame, the highest volume order used and the preceding window's extrema. Window zero describes the input. Every subsequent window includes its left endpoint and every intermediate chart check. Track the discrete degree independently with oriented preimages when exact integer counts are needed.

## Domain and reproducibility

The code checks the sphere and tangent errors below 10⁻¹¹, nearest-neighbour dots above 0.6, |P| ≤ 0.1, |E| < 1 and absolute principal face angles below π/3 − 0.08 at entry and after each subflow. These are conservative numerical guards. The small branch, lift, convergence and supported quadrature checks are also mandatory. A stopped run is outside the numerical contract. A quadrature limit may be reached inside the chart. The time step bound alone gives no stability guarantee.

The star kicks bracket two implicit field half-steps and a normalized-chord kinetic update. The latter uses four time nodes, analytic segment moments, and adaptive triangle moments for the current and its transpose. Gauss–Jacobi nodes are generated from the tridiagonal recurrence. Volume integration is diagnostic only. Reduction order is fixed. Time stamps, paths and timings are excluded from run data. Reproducibility is for a fixed binary, input and floating-point environment. Preserve the compiler, flags, input digest and executable digest externally.

`torphy.py` supplies `write_state`, `read_state` and `run`. For a minimal end-to-end example using both modes of access, see `smoke.py`. The test does not qualify long trajectories, topologically nontrivial inputs or stability under all disturbances.

## M12.3 · safe preparation and development

The recorded inventory is `SOURCE_SHA256SUMS`. It covers the 23 specified files and excludes itself. Its digest is pinned outside this directory in the task document. Keep build products, development records, future releases and run records outside the committed folder. Use a single library thread.

```sh
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 BLIS_NUM_THREADS=1
shasum -a 256 -c SOURCE_SHA256SUMS
python3 -B prepare_m12_3.py ../rest-check --rest-only
python3 -B prepare_m12_3.py ../static-check
python3 -B development_m12_3.py ./solver_v2 ../development
python3 -B test_m12_3.py ../development > ../test-report.json
```

Use fresh destinations. The two preparation commands are independent alternatives, both static. The second additionally reconstructs the six launch files in the new directory. It only uses the two rest files as numerical inputs. Its energy, chart, independent degree and Gauss observations for each state are in `static.json`. Compare the returned input hashes to the inventory. Different floating-point libraries may change the final bits of generated files. The registered input bytes under `inputs/` are authoritative. Never substitute regenerated arrays for a primary run.

The rest check evaluates a constrained static gradient on the full grid. With the positive triangle map A equal to minus the geometric current, it compares the tangent component of grad V + q Aᵀ ∂W/∂E to zero. It removes the longitudinal component of ∂W/∂E by an independent periodic scalar solve and checks the remaining field, its harmonic component and curl. Vanishing P and flat zero phase complete the rest conditions. Only the two rest hashes are eligible for this differentiation.

The development generator can only supply sides 8 and 12. It uses no large input. There are seven calls, sixteen C++ steps in total. The tests read the five moving records, the two timing intervals, a small independent reference and deliberately damaged copies in a temporary directory. They also test decision logic with synthetic schedules. A printed PASS qualifies those checks only. `qualification.json` records one machine's measurements. For the timing reconstruction use the original filesystem immediately after generation. Copying an archive can change modification times. Raw development hashes, elapsed times and end-state hashes can be machine dependent.

## Independent measurements

- `measure_m12_3.py` uses quaternion multiplication and cross products for the texture and log-amplitude clock products for the faces. It shares energy over the primal cells. The signed charge is integrated from the normalized input vertices with a paired-edge Gauss–Legendre rule. Two independent orders are retained. The integer degree uses the exact binary coordinates, four body diagonals and both specified rays. Exact coordinate-plane exclusion covers the degenerate dispersion control.
- `reader_m12_3.py` recomputes the signed and absolute charge fractions, energy fractions, full shells, offsets, half radii and outer radii from states. Center offsets are taken in the minimum-image chart about each maximum with the even half period assigned to the negative side. Charge offsets use signed charge. For zero sector the profile is taken at the origin and the maximum translated five-ball energy is measured separately.
- A frame's diagnostics and density files are required corroborating evidence. They never supply the physical scores. Intermediate substep extrema are checked for consistency with the recorded endpoints and the numerical guards. Hidden intermediate states cannot be reconstructed from snapshots. Whole-file digests preserve the submitted history. They cannot establish who ran a program or whether unreported runs occurred.
- `verdict_m12_3.py` reads the raw record again. The decision accepts no externally supplied score summary. Its exit values are 0 for PASS, 1 for FAIL and 2 for INVALID. Problems with provenance, input bytes, a receipt, a numerical test, a control or an audit take priority over a physical failure.

## Reserved procedure after public registration

Do not use the commands in this section for rehearsal. There is deliberately no authorization file in this distribution. Independently confirm the published revision, merged registration, time order, external audit and author decision. The offline checks bind supplied records and require explicit attestations. They do not authenticate a person's identity or query the forge.

1. In a new external directory `$RUN` keep exactly `registration.md` (unmodified merged task bytes) and `release.json`. Obtain `$RELEASE`, the SHA-256 of that JSON, separately from the author. A release must name `task` as `M12.3`, set `author_release`, `prior_qualification` and `architect_approval` to true and `early_access` to false. It carries the 40-hex commit IDs `torus_commit` and `openwave_merge`, zoned ISO timestamps `merge_utc` and `release_utc`, the SHA-256 strings `registration_sha256`, `source_manifest_sha256` and `executable_sha256`, and the compiler version `compiler` and ordered `flags` from `record_m12_3.FLAGS`. Preserve the environment and build log. A digest entered by the operator on their own is insufficient authority.
2. On the authorized host only, the full command is `python3 -B record_m12_3.py "$RUN" --release-sha256 "$RELEASE" --binary ./solver_v2 --collect-after-author-release`. Preserve partial output if it stops. An interrupted or prematurely accessed suite is INVALID. No retry or replacement is permitted under the same plan. The execution log records start, end, portable arguments, immutable identities, exit and output hashes for each arm. The closing receipt binds the log.
3. Independently read the completed record with `python3 -B reader_m12_3.py "$RUN" --release-sha256 "$RELEASE" > ../observations.json`. This includes the post-release reference for the prescribed one-step observation. The additional reference increases segment, time and triangular quadrature orders by two. Keep this output outside the record. Any inconsistency requires an audit and retention of the failure.
4. The independent reviewer records `review.json` inside the run directory with `closed` equal to the SHA-256 of `closed.json`, `release` equal to the independently supplied digest, a named `reviewer`, booleans `no_early_access` and `audit_complete`, and `unresolved_error`. Only true, true, false respectively permit a physical verdict. Preserve the substantive audit separately. Run `python3 -B verdict_m12_3.py "$RUN" --release-sha256 "$RELEASE" > ../verdict.json`. Retain the output, original registration, audit, attempts and raw evidence for every outcome.
