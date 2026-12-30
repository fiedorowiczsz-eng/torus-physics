# M12.2 · Coupled 3D step comparison

**C4 PASS · C5 PASS · aggregate PASS** under [OpenWave registration #861](https://github.com/openwave-labs/openwave/pull/861). These are author-side results for the registered split map on two finite grids through T = 0.15. Maintainer review of the results is separate.

The BS control explains why we saved stages. On C4 its first kick missed by 0.02891 while the endpoint differed by only 2.78e-17. See the [method note](research/m12_2_method_note.md), [receipt](research/data/m12_2_receipt.json), [file list](research/data/m12_2_files.csv) and [second auditor's report](audit/second/REPORT.md) with [18 dispositions](audit/second/claims.json).

**The first P was observed before registration merged.** The maintainers checked magnetic activity from the published initial bytes. The [disclosure and author's decision](admission/disclosure.md) identify that observation and its limits. The [access log](logs/access.jsonl) then records one collection, an [anchor](logs/independent-anchor.json) and assessment. The [change record](notes/CHANGES.md) distinguishes the two reviews and describes this public edition.

## Read the record offline

Use a fresh checkout of the exact results commit. Work **in this directory** (`openwave/m12_2/results`). Keep any output outside this directory. The inventory includes empty logs. On CPython 3.12.16 with NumPy 2.3.5, run

~~~sh
python3 -IB verify.py
~~~

The verifier checks [every file](SHA256SUMS), runs seven offline checks and compares their output byte for byte with the deposited records. It uses no network. The original host ran little-endian x86-64 macOS with Accelerate and one library thread. A change of numerical stack can affect final digits. Inspect any discrepancy before interpreting it.

For a smaller inspection after checking the inventory, use

~~~sh
python3 -IB check_record.py
python3 -IB reproduce.py work/m12-primary
~~~

The [custody checker](check_record.py) uses the standard library. The [short reader](reproduce.py) recomputes comparison peaks and the B and BS controls from saved arrays, then applies the decision rules using the sealed summaries for the remaining gates. The [second auditor](audit/second/REPORT.md) separately checks stored transitions with Padé [5/5] and nine-node Newton–Cotes quadrature. This is a second calculation on the same host. It cannot certify independent laboratory replication.

**Do not run the archived trial, collection or assessment commands.** The parent directory and the mirrors in `work/` and `input/` preserve the registration-era sources, including the original reservation of C4 and C5. The [registered source](https://github.com/fiedorowiczsz-eng/torus-physics/tree/34e981366ec986c23cc4b737028957258147e8a0/openwave/m12_2) is fixed at `34e981366ec986c23cc4b737028957258147e8a0`. Recorded paths and historical commands refer to their original working directories. No reader restarts a history.

## Sources and attribution

Szymon Fiedorowicz supplied the results and compute with AI assistance. The repository's Apache License 2.0 applies to the submitted code. The OpenWave Authors retain their notices in [LICENSE](admission/LICENSE), [NOTICE](admission/NOTICE) and [THIRD_PARTY_NOTICES](admission/THIRD_PARTY_NOTICES). The markdown snapshots under `admission/` preserve their original bytes. For their relative links, use the [task](https://github.com/openwave-labs/openwave/blob/5e5c23d4d697e767cf010f5477dbec1f5c84fae6/openwave/xperiments/m12_torphy/research/tasks/m12_2_task_details.md), [canonical theory](https://github.com/openwave-labs/openwave/blob/5e5c23d4d697e767cf010f5477dbec1f5c84fae6/openwave/xperiments/m12_torphy/research/m12_theory_canonical.md) and [roadmap](https://github.com/openwave-labs/openwave/blob/5e5c23d4d697e767cf010f5477dbec1f5c84fae6/openwave/xperiments/m12_torphy/research/m12_roadmap.md) in the accepted tree. The attributed excerpts from @xrodz document the [review](https://github.com/openwave-labs/openwave/pull/861#pullrequestreview-6562944753) and [approval](https://github.com/openwave-labs/openwave/pull/861#pullrequestreview-6563727428) of the registration.
