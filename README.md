# Start-Authorization Control for Rush-Order Rescheduling in Flexible Job Shops

An incoming rush job competes with operations already queued on machines. This repository contains the code and derived data for two computational studies of which starts a dispatcher can still prevent before a replacement schedule takes effect. Both studies use public processing routes, zero setups and simulated arrivals, command times, due dates and deployment delays. Costs are total weighted tardiness. Results describe the development instances.

## Check the archived results offline

Use CPython 3.11.9 in a fresh environment. The numerical analysis used NumPy 2.4.4 and Matplotlib 3.10.8. Run commands at the repository root, with assertions enabled. The installation command can be skipped if dependencies are already available.

```sh
python -m pip install -r requirements.txt
python -I -B -X utf8 numeric/check_values.py
python -I -B -X utf8 numeric/verify_intervals.py
python -I -B -X utf8 diagnostics/verify.py --numeric numeric/data
python -I -B -X utf8 numeric/draw_figures.py
```

These four checks run without a solver or internet access. They write or replace generated files under `numeric/checks/` and `numeric/figures/`, and print results to the console. The archived inputs remain unchanged. The two verification commands ending in `verify_intervals.py` and `--numeric numeric/data` print JSON.

| Question | Data and verification path |
| --- | --- |
| What are the exact costs of the control regimes? | [Study I](exact/README.md) covers 232 routings in 212 groups, with 1,392 states. [Cost summaries](numeric/README.md) use equal group weights. |
| What was delivered before each deadline? | [Study II](timed/README.md) covers 400 routings, 2,400 states and three budgets. The 43,200 method scores include 4,608 reused rows. |
| Do the confidence intervals and sensitivity analyses agree? | [Numeric checks](numeric/README.md) reproduce the paired comparisons and verify 240 archived interval endpoints. |
| How many bounds, moves and accepted packets were checked? | [Diagnostics](diagnostics/README.md) link the cost tables to 8,352 exact records, 38,592 distinct executions and 2,067 reinsertion cases. |

## Rebuild the inputs and run solvers

The repository contains source mappings and digests. The two upstream archives and converted inputs are excluded. Consult the source projects for applicable terms.

* [Wang benchmark repository](https://github.com/wrqccc/FJSP-DRL/tree/2cf81b13f5044451e78cf780f8fb3e7eeac054c1) provides the S1 and S2 instances.
* [Classic benchmark mirror](https://github.com/dmorill/FJSSP_SDST_Instances/tree/0f42653bbf16dcc3220980c8b3fdd3b8f64ba1e6) provides the Hurink and Brandimarte routes. The converter discards setup matrices.

```sh
python -I -B -X utf8 prepare_instances.py --download
```

This optional command downloads the two fixed revisions into `cache/`. Only the 632 files in [sources.csv](numeric/data/sources.csv) are selected. SHA-256 is checked for the original bytes and again against [catalog.json](catalog.json) for the normalized text. The converter writes `instances/` only after all inputs pass. For offline use, save the two GitHub commit ZIPs as `cache/wang.zip` and `cache/classic.zip` and omit `--download`. Keep caches and generated inputs local.

1. Install OR-Tools 9.15.6755 using `python -m pip install -r timed/requirements.txt`. The [exact solver](exact/README.md) includes a two-case self-test and a command to compare new results with archived costs.
2. Follow the [timed solver build and smoke test](timed/README.md) on 64-bit Windows with MSVC 14.40 and AVX2. The original system used an Intel Core i7-14650HX, Windows build 26200, and four pinned workers. The smoke tests for both studies use constructed examples and can run before downloading the routing files.

Full runs are optional and may require substantial time and storage. The drivers can generate new schedules and check their feasibility. Full historical calendars, binary libraries and individual historical packet payloads are excluded. A new timed run can change the ranking as well as the clocks. The archived comparison distinguishes in-process callback acceptance from whole-function return. Neither measures a factory communication network.

## Versioning

Record the Git commit ID when citing a snapshot. The top-level `SHA256SUMS` lists every distributed file except itself. Code preparation and verification included AI assistance. Figures are drawn programmatically from recorded data.
