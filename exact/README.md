# Study I · Exact single-wave optimization

This directory contains the executable CP-SAT models, instance generator, schedule decoders and objective checks for the 232 zero-setup routings in Study I. The six optimized regimes and the derived global rule are described below. No precomputed objective or calendar enters optimization. The command-line driver uses the archived table only to check the resulting rows.

## Running the code

Use Python 3.11 with OR-Tools 9.15.6755. The source experiments used CPython 3.11.9. Run from the repository directory containing `catalog.json`, `exact/`, and `numeric/`. All solver calls use one CP-SAT worker. Python assertions validate calendar feasibility, objective values and optimality bounds, so keep assertions enabled.

The following test uses two hand-built examples. It requires neither benchmark files nor archived values and writes no output files.

```sh
python -I -B -X utf8 exact/run_exact.py --self-test
```

In the first example the optimal costs in CONT, STBY, BSTR, IMM, COM, APP and GLOB order are 48, 17, 9, 17, 17, 9 and 9. The second example has an empty control window and zero optimal cost. These fixtures check the implementation and are excluded from the study.

For a benchmark run, first prepare the normalized routing files as described in the repository instructions. The following examples solve one state, all six states of one routing, or the full study. Use a new output path for each invocation.

```sh
python -I -B -X utf8 exact/run_exact.py --key HE01 --width-code 1 --rho-code 2 --output results-one
python -I -B -X utf8 exact/run_exact.py --key HE01 --output results-six
python -I -B -X utf8 exact/run_exact.py --all --workers 4 --output results-study-i
```

Default comparison uses `numeric/data/exact_values.csv`. Add `--no-compare` to solve without reading that file. The default is one Python process. Up to four processes can solve independent states. Wall-clock cutoffs may affect which certification pass finishes, and tied optima may yield different calendars.

## Data and state generation

Each entry of the `exact` mapping in `catalog.json` identifies a normalized file, its SHA-256 checksum, job and machine counts, group and family. Output routing IDs are the one-based positions of sorted keys. Group IDs are the one-based positions of sorted unique group names. This keeps the three related Hurink variants in one group. The public repository versions, paths, file digests and copied job indices are listed in `numeric/data/sources.csv`.

`routing.py` verifies the normalized file checksum and zero-setup format. At each step the incumbent dispatch minimizes the tuple (completion time, processing duration, start time, job index, machine index). Its completion dates become the regular due dates. The copied job index is the integer value of the SHA-256 digest of the ASCII string `MF04.20261229.` followed by the group name, reduced modulo the number of regular jobs. Regular jobs have weight 1 and the arriving job has weight 8.

The incumbent makespan is C and its mean operation duration is p. The arrival epoch is round(0.6 C). The command epoch is one rounded tenth of p later, with a minimum increment of one. The deployment delay after that is round(width_code × p / 4), also at least one. Width codes are 1, 4 and 8. The rush due date is arrival plus round(rho_code × fastest routing duration / 2) for codes 2 and 3. Ties round up. The full study contains 1,392 states and 212 groups.

## Optimization and replay

| Regime | Computation |
| --- | --- |
| CONT | Keep all incumbent starts strictly before deployment and optimize the continuation. |
| IMM | Choose the machines to stop at the command epoch. Propagate holds along both machine and job chains. |
| APP | Preserve short window operations and choose the controllable straddling starts to hold, using the lossless zero-setup reduction. |
| COM | Use a single threshold for the machines selected for control. The full-window model allows short starts to be blocked. The threshold must lie in the admissible interval of every minimal blocked operation. |
| STBY | Stop all machines at the command epoch. |
| BSTR | Hold all controllable straddling operations while retaining the shorter operations. |
| GLOB | Take the minimum of CONT, STBY and BSTR for this state. Ties are reported in that order. This is a retrospective comparison. |

1. `primary.py` solves CONT, IMM and APP with optional machine intervals and non-overlap constraints. It retains the original auxiliary one-machine and truncated routing problems used to obtain feasible starting schedules. The pass limits are 5, 30 and 180 seconds per solve, with seeds 20261229, 20261230 and 20261231. Only unresolved computations advance to another pass.
2. `global_rules.py` defines the fixed histories of STBY and BSTR. `certify.py` reuses a proven solution with the same launched history when available. Otherwise it optimizes the remaining operations with the APP optimum as a lower bound, a 35-second limit and seed 245170.
3. `common.py` recovers minimum stop intervals and checks the APP schedule for single-timer feasibility. When this schedule is feasible for COM, the APP bound establishes its optimality. Otherwise the IMM schedule supplies a feasible solution and the APP value supplies a lower bound for a CP-SAT model of COM. The passes use 3, 30, 180 and 900 seconds per solve and seed 2026123008.
4. `certify.py` replays machine capacity, processing times, job precedence and blocked starts from the decoded calendars. It checks that every reported cost matches a lower bound. Its diagnostics include the universal timer menu size and the product of the movable job weights and the straddling-duration bound. See [source inventory](SOURCES.md) for the original routine names and fingerprints.

The code retains the study's formulations and decoding logic. This distribution processes the stages for each state in memory, so it does not need intermediate project files. A matching lower bound may certify an optimum without a CP-SAT call. The output records such cases, equivalent histories and reuse. These files contain solver results and feasible witnesses. They do not constitute independently checkable SAT proof traces.

## Output and comparison

- `exact_values.csv` contains the numerical archive's 16 columns followed by GLOB. The comparison checks every input field and derives the reference GLOB directly from the three archived costs.
- `states/<routing>.<width_code>.<rho_code>.json` stores the incumbent, clocks, copied index, due dates, weights, solver status, lower bound, optimal calendar, regular and weighted rush costs, and a threshold for each machine. Calendar rows are [job, operation, machine, start, completion] with zero-based indices. A threshold equal to the deployment epoch means no active stop. GLOB identifies which calendar was selected. In the status fields, SANDWICH or equal_bounds denotes matching bounds, one_timer denotes a feasible one-timer APP optimum, and same_history denotes reuse of a certified fixed history.
- `summary.json` states the number certified and the comparison outcome. A numerical mismatch produces a nonzero exit and lists the computed and archived values. If a state remains unresolved after the allowed passes, the process exits with an error and leaves any completed outputs for inspection. A directory without a successful summary must be treated as incomplete.

The separate numerical verification scripts use archived costs for aggregate statistics and figures. The hardware-dependent time-budget study has its own driver.

