# M12.3 · Free particle stability on TorPhy v2

**PASS** under the [registered test](https://github.com/openwave-labs/openwave/blob/0fafaf2f099eeed987e8bd2195c2f46e35c79a3d/openwave/xperiments/m12_torphy/research/tasks/m12_3_task_details.md). The [formal result](verdict.json) reads “all primary and control gates met”. There were no confirmed losses, isolated misses or step disagreements. The [author-side review](review.json) and the [formal process receipt](audit/score.json) identify the reviewed record. OpenWave maintainers decide row 4.

**Scope**: A prepared degree-one classical texture retained a resolved core after two different 2% energy kicks on periodic unit lattices of sides 18 and 24, sampled every 0.5 through times 36 and 48 respectively. This tests two box sizes at fixed spacing. Formation, an electron interpretation, continuum convergence and indefinite stability remain open. The states, stabilizer, couplings and tests were supplied. See the [earlier exploration](../m12_v2/m12_3_design_log.md).

## One collection

All 14 runs finished once, for 54,604 steps and 774 frames. The minima below apply to the eight primary histories. F tests dispersion in sector zero. The observation and omission copies compare one magnetic step. The two copies per box were scheduled before execution. Times are elapsed seconds per run.

| Run | h | Steps | Frames | Peak abs. relative drift | Min. B5 | Min. H5 | Wall s |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `C-R_18_h` | 0.01 | 3600 | 73 | 3.43826e-07 | 0.674482 | 0.544663 | 320.61 |
| `C-R_18_half` | 0.005 | 7200 | 73 | 8.59489e-08 | 0.674483 | 0.544663 | 623.58 |
| `C-A_18_h` | 0.01 | 3600 | 73 | 3.39072e-07 | 0.671175 | 0.542827 | 317.15 |
| `C-A_18_half` | 0.005 | 7200 | 73 | 8.47579e-08 | 0.671175 | 0.542827 | 625.03 |
| `F_18` | 0.01 | 1800 | 37 | 9.50396e-06 | n/a | n/a | 65.38 |
| `C-A_18_observe` | 0.01 | 1 | 2 | 1.12074e-09 | n/a | n/a | 0.52 |
| `C-A_18_omit` | 0.01 | 1 | 2 | 1.12603e-09 | n/a | n/a | 0.51 |
| `C-R_24_h` | 0.01 | 4800 | 97 | 2.82442e-07 | 0.588693 | 0.477315 | 821.71 |
| `C-R_24_half` | 0.005 | 9600 | 97 | 7.06059e-08 | 0.588696 | 0.477315 | 1577.81 |
| `C-A_24_h` | 0.01 | 4800 | 97 | 2.74494e-07 | 0.582326 | 0.473028 | 824.40 |
| `C-A_24_half` | 0.005 | 9600 | 97 | 6.86191e-08 | 0.582326 | 0.473028 | 1520.91 |
| `F_24` | 0.01 | 2400 | 49 | 9.61159e-06 | n/a | n/a | 186.07 |
| `C-A_24_observe` | 0.01 | 1 | 2 | 8.36663e-10 | n/a | n/a | 1.06 |
| `C-A_24_omit` | 0.01 | 1 | 2 | 8.39926e-10 | n/a | n/a | 0.62 |

The tightest primary fractions all occurred at t = 14 in `C-A_24_h`. B5, A5, B7, H5 and H7 reached 0.582326, 0.579022, 0.859190, 0.473028 and 0.709542 against floors of 0.45, 0.43, 0.60, 0.35 and 0.50. Charge and energy half radii ranged from 3.742 to 4.583 and 4.123 to 5.099 respectively within [2, 7]. The largest absolute difference across 340 time pairs was 3.912e-6 for a fraction (limit 0.02) and zero for any half radius (limit 0.5).

For F the minimum of the peak H5 in the second half was 0.105193 on side 18 and 0.055955 on side 24 (required below 0.35). Omitting the magnetic impulse changed P by 3.911e-7 and 3.376e-7 respectively (required above 1e-10). Both ordinary observations agreed with the independent reference within 1.12e-16. Across all frames the largest Gauss, Bloch and sector residuals were 5.272e-16, 6.662e-16 and 4.441e-16. The least edge cosine was 0.910600, above sqrt(3)/2.

Read [frames](frames.csv), [signed differences](comparisons.csv), [margins](margins.csv), [step extrema](step_extrema.csv) and [limits](limits.json) alongside the full [reader output](observations.json) and [independent measurements](audit/recomputed_frames.json). The [summary](summary.json), [postcheck](postcheck.json) and [decision](decision.json) are snapshots **before** the independent review.

## Verify the record without evolution

Use a checkout at [openwave-m12-3-results](https://github.com/fiedorowiczsz-eng/torus-physics/tree/openwave-m12-3-results). Start in this directory. The [original source](../m12_v2/README.md) at [34a0142595295b6cef38762e62ab3faedf780d79](https://github.com/fiedorowiczsz-eng/torus-physics/tree/34a0142595295b6cef38762e62ab3faedf780d79/openwave/m12_v2) remains byte-identical. The Git commit pins both the [individual files](RAW_SHA256SUMS) and [14 ZIP archives](ASSET_SHA256SUMS) of the [data release](https://github.com/fiedorowiczsz-eng/torus-physics/releases/tag/openwave-m12-3-results). Git holds the observations and receipts. Each release asset holds one output directory with two logs and all state and density arrays, with 1,028,920,320 binary bytes across the suite. Check both inventories before using any data.

~~~sh
set -eu
here=$PWD
shasum -a 256 -c RESULTS_SHA256SUMS
(cd ../m12_v2 && shasum -a 256 -c SOURCE_SHA256SUMS)
work=$(mktemp -d)
mkdir "$work/zips" "$work/record"
gh release download openwave-m12-3-results --repo fiedorowiczsz-eng/torus-physics --pattern '*.zip' --dir "$work/zips"
(cd "$work/zips" && shasum -a 256 -c "$here/ASSET_SHA256SUMS")
for file in "$work"/zips/*.zip; do unzip -q "$file" -d "$work/record"; done
cp registration.md.txt "$work/record/registration.md"
cp release.json closed.json execution.jsonl "$work/record/"
(cd "$work/record" && shasum -a 256 -c "$here/RAW_SHA256SUMS")
cp review.json "$work/record/"
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1
export VECLIB_MAXIMUM_THREADS=1 BLIS_NUM_THREADS=1 NUMEXPR_NUM_THREADS=1
python3 -B ../m12_v2/verdict_m12_3.py "$work/record" --release-sha256 5e03a57f3cdeb5d3a880fc594671e46dfc2c0b00d0b5dd3cd4d9e1a9f0548e7f > "$work/verdict.json"
diff -u verdict.json "$work/verdict.json"
~~~

The last command compares the original output with a fresh read of the saved states. The frozen verdict script includes a two-order first-step reference. Other platforms can differ in the last bits. Preserve and investigate any discrepancy. No collection or solver run is needed or authorized. The [build log](build.log), [schedule](preflight.json), [launch record](once.json) and [execution log](execution.jsonl) record the build, environment, flags and per-run arguments. The receipt is an author-side assessment. Matching digests establish byte identity only.

## Dated deviations and public copies

- 2026-12-31 UTC. [Registration #869](https://github.com/openwave-labs/openwave/pull/869) merged at 16:10:55. [Release](release.json) followed at 16:32:00 and the [separate digest](author_digest.json) was recorded at 16:41:23. Two preliminary power checks required a parsing fix. The [screen listing extract](session_listing.json) and [operator notes in Polish](operator_notes.json) document a launcher failure before the one collection at 16:42:09. [Closure](closed.json) followed at 18:37:19. No arm was replaced or repeated.
- 2026-12-31 UTC. The reviewer retained both energy diagnostics, documented below. No numerical threshold, initial state or observation changed. Formal scoring ended at 20:21:31 UTC, exit 0.
- 2026-12-31 UTC. The public `once.json` uses portable paths. The original lock hash in the operator notes and postcheck remains the original hash. The build log replaces two installation paths and the summary replaces an internal package label. The listing and process receipt are extracts. These metadata copies have their own digests. The registration bytes carry an extra `.txt` extension to preserve OpenWave-relative links as source text. The 1,580 original files, review and verdict are unchanged.

## Independent audit scope and path

OpenAI Codex (GPT-6.3 Astra) served as the author-side AI reviewer in a separate session from the collection operator, on the same Mac. The reviewer knew the preliminary outcome. This was an unblinded author-side audit under [sections 4 to 5 of the registration review](https://github.com/openwave-labs/openwave/pull/869#pullrequestreview-6576154138). The maintainers decide row 4.

**Provenance.** The reviewer retrieved [the merged registration](https://github.com/openwave-labs/openwave/blob/0fafaf2f099eeed987e8bd2195c2f46e35c79a3d/openwave/xperiments/m12_torphy/research/tasks/m12_3_task_details.md), checked the maintainer edit `14ab05a` and the review, resolved `openwave-m12-v2-freeze` to [`34a01425`](https://github.com/fiedorowiczsz-eng/torus-physics/tree/34a0142595295b6cef38762e62ab3faedf780d79/openwave/m12_v2), and compared the page, the source manifest and all 23 files byte for byte. The author's explicit post-merge release and separate digest-only message were read directly in the conversation and matched against the receipt and release bytes. The review covered the build log, retained executable hash, 28 execution entries, 14 receipts and output fingerprints, 54,604 scheduled steps, the preflight, single-attempt lock, closure and postcheck. All 1,580 original files were hashed, copied without hard links, compared byte for byte and checked again after scoring. Only the working copy received the review receipt.

**Independent measurements.** Separate Python/NumPy code, with a small C accelerator for tetrahedral quadrature, processed **774/774 binary frames**. It recomputed energy by tangent Gram products and clock losses, signed charge at both registered quadrature orders, fixed-sector Gauss, Bloch, chart and edge tests, energy maxima, radial profiles, flux cuts and all localization scores. Exact determinant signs gave 5,504 degree results on the charged states. The free plane excluded both rays exactly for the remaining 688 results. The reviewer also checked all 24,115,320 edges with integer arithmetic and cross-checked 546 sites across 106 critical frames using a separate NumPy simplex integral. Static stationarity was checked on the two rest files only.

The audit reconciled all 774 frame rows and **340/340** paired rows against the observations, checked the signed fine-minus-coarse differences including B5 and B7, and applied the registered precedence. Numerical limits cover every arm. Localization gates cover the eight primary runs and the launch of each one-step copy. Each charged frame uses its own independently measured maxima. F uses the fixed origin and an all-center scan. An ineligible launch or an interrupted run invalidates the suite, with no retry. There were no confirmed losses, isolated misses or step disagreements.

**Exceptions and limits.** At 16:41:40 UTC on 31 December 2026 the first screen session, 49726, was already dead. The recorded listing showed only the registration and release files in the record and no orchestration log, lock, collector streams or execution log. The launcher writes the lock before starting the collector, which logs each start before invoking the solver. The subsequent environment probe, lock at 16:42:09 UTC and first logged arm at 16:42:30 UTC support a pre-collection launcher failure. The evidence shows no interrupted arm. The exact cause is unknown. The no-early-access assessment also relies on author and operator disclosures. Local timestamps and hashes cannot exclude unreported activity on another copy or outside the retained history.

The closest drift was **9.6115914 × 10⁻⁶** in F on side 24 at t = 2 against 10⁻⁵, confirmed independently using planar angles in extended precision. An initial diagnostic using unnormalized stored coordinates exceeded the reviewer's extra 10⁻¹¹ energy comparison in 200 frames, with a maximum difference of 3.92 × 10⁻¹¹, within the registered 10⁻⁸. Evaluating the energy on unit directions, as prescribed, reduced the maximum difference to 7.11 × 10⁻¹⁵. Both checks were retained. No recorded state or threshold changed.

The reviewer checked intermediate extrema from logs and endpoints, with no replay of unobserved substeps. The magnetic check compared archived momenta, Gauss residuals and logged impulses. The full two-order first-step reference came from the pinned reader. No collection or solver run was repeated. After the audit the unchanged `verdict_m12_3.py` read the reviewed copy afresh and returned **PASS** (exit 0). This result concerns the sampled finite windows at fixed spatial spacing.

| Record binding | SHA-256 |
|---|---|
| Source inventory | `fe7b8afa7407a9bd73b3d4a4174e8ee636123f1ed09ed5f9882408220b080684` |
| Raw inventory before review | `d3461f13d407a795f7141f2781b9cbfa9e9ab50c70f9c5e82932d614d522be1f` |
| Author release | `5e03a57f3cdeb5d3a880fc594671e46dfc2c0b00d0b5dd3cd4d9e1a9f0548e7f` |
| Closure | `5599d0eedd41b29e015ef8f1a9de13e12021d6bde8829ec1b7274f53fa9b27bf` |
| Reviewer receipt | `774fc5c53d31cdde508de2d35a43291f1656b68e8d44dfa3e1b7d5f7efbacd31` |
| Formal output | `624baf03603edb42fd706e31033c07b2aed044409d5abe65def3a6cb3fe362c1` |
