# Verification of certificate, move and delivery counts

These checks use existing observations from the two studies and the separate reinsertion tests. They require only Python 3.9 or newer and the standard library. Run the first command from the directory containing this file. The second also compares every exact cost and every timed method row with the companion tables, including the rows that reuse another method's run.

```text
python -I -B verify.py
python -I -B verify.py --numeric ../numeric/data
```

Successful runs print the same JSON as `summary.json` and exit with status zero. The script reads the three CSV files directly. It checks the study grids, bounds, timing relationships, admissible reuse, reported totals and selected rounded results. It does not read the reference JSON as input, contact a network or invoke an optimizer.

The routing and group numbers follow the one-based identifiers in `numeric/data/sources.csv`. In the two study tables, `window` is the multiplier of mean incumbent operation duration and `due_factor` is the multiplier of minimum rush processing time. Each routing has six combinations. `crossing` counts controllable operations straddling deployment. All costs are total weighted tardiness.

## Study I · Exact results

Each row in `exact_bounds.csv` identifies a routing, window, due factor and regime. The 1,392 states have six regime records each. `window_ops` counts incumbent operations scheduled to start from command enactment up to, but excluding, deployment. The script checks that the archived lower bound (`lower`) equals the recorded cost of the feasible plan (`feasible`).

| Final recorded route | Interpretation |
|---|---|
| OPTIMAL | The solver returned the optimal status. |
| SANDWICH | The available feasible cost already matched the lower bound at the recorded step. |
| reuse | An earlier certificate applied to the same physical prefix or an equivalent decision set. |
| one_timer | The APP solution admitted a single common timer, or no timer, so its cost also attained the lower bound for COM. |

The `source` field identifies reused regimes. `single_machine` denotes the auxiliary problem allowing at most one immediate machine halt. `fixed_0` and `fixed_1` denote previously evaluated fixed prefixes from two auxiliary lookahead policies. Empty source fields refer to the regime's own final step. Route counts describe final records and cannot be used to count all historical solver invocations.

Of 394 states with no window starts, 67 have a direct zero-cost CONT match and the same zero cost in every regime. Nonnegativity supplies the lower bound. Nine additional **regime records** have positive direct matches for fixed prefixes, five for STBY and four for BSTR. Here APP supplies a valid lower bound. The script checks these equalities row by row. These records support the certification accounting. Independent schedule feasibility and global optimality checks require the underlying scheduling inputs and proof procedures.

## Study II · Accepted results and time limits

`timed_runs.csv` has one row per actual execution. The key is `group, window, due_factor, ms, arm`. The size is the number of regular jobs and each routing has ten machines. The group, state and budget together identify one of 7,200 comparisons. With zero controllable crossings only N and R ran. A, K, E and U used N's result for scoring. Thus 1,152 such comparisons account for 4,608 reused rows among the 43,200 method scores. The 38,592 executions each contribute exactly once to delivery counts.

* All fields ending in `_us` use microseconds. The deadline is 1,000 times `ms`. `append_us` records when runtime reconstruction and validation of the standing append plan finished. `signed_us` is the final accepted packet time, or zero when no packet arrived. `returned_us` records whole-function return. Equality with the deadline counts as late.
* `packets` counts accepted packets and `insert` counts the initial common insertion. During extraction, each archived packet's digest, acceptance time, source and cost sequence were checked against its run. Subtracting the initial insertions from all accepted packets gives the count of subsequent strict improvements. The CSV retains run totals and final timestamps only.
* `baseline` is the cost after the initial insertion phase, using the standing append rule if no insertion arrived on time. `receipt` is the final callback cost. Strict return uses the baseline whenever the function returned at or after the deadline. Among 2,275 late returns, 639 scores change. Of the 17 executions without accepted packets, all at 10 ms, five also reached the deadline during fallback reconstruction and verification. The pre-agreed fallback was available at time zero for scoring.
* For R, `stage` is the recorded model or solver status. `setup_us` gives model construction duration when completed. `solver_us` is the elapsed time from run start at solver return. A missing stage and blank times indicate no construction. NO_TIME with a setup duration and no solver return indicates construction only. Solver return is recorded even for UNKNOWN. The number of callbacks is unnecessary for this classification. Across the 600 R runs on 40-job S1 at 10 ms the respective counts are 9, 591 and 0.
* For A and U, `first_cost` and `first_mask` give the first-stage cost and numeric pause mask. When search did not run, the recorded defaults are the baseline, zero mask and zero rounds. `rounds` counts scans entered, including scans interrupted later. Each cell uses positive-crossing comparisons with equal baseline, first cost and first mask. Its ratio is the sum of A rounds divided by the sum of U rounds. The eight 50 ms and 200 ms ratios range from 1.26 to 1.58 after rounding.
* The fallback sensitivity excludes a whole comparison when any executed method received no packet. Savings are the smallest of the percentage reductions in aggregate callback cost of A relative to K, E and R. On 40-job S1 at 10 ms the estimate falls from 3.16% to 0.33% after excluding nine comparisons. This sensitivity analysis leaves the primary sample unchanged.

## Reinsertion checks

`move_checks.csv` retains counters for 99 small test cases, 1,392 mapped Study I states and 576 stress tests. The case number is local to each suite. The recorded totals comprise 30,076 deletions (`removed`), 1,087,120 post-deletion completion checks on remaining movable operations (`endpoints`), 234 head restorations on deletion (`promoted`) and 12,272 head displacements on insertion (`lost`). Each candidate gap (`positions`) was either cyclic or legal. The 402,309 legal gaps were checked for the inserted operation's completion time and total cost in the original tests. The CSV permits recounting the checks. It contains no individual schedules or per-job endpoint vectors.

## Evidence boundaries

Extraction compared all 7,200 compressed comparison records to the verified timing ledger and checked all 389,813 accepted packet digests. The exact-state records were linked to the independent replay ledger and the additional fixed-prefix and common-timer records. All three move-test suites were checked against their recorded file digests. This extract omits machine environments, private paths, scheduling inputs, full calendars and binary artifacts. It supports recounted diagnostics and paired cost comparisons. It cannot reproduce machine timing or independently replay the original packet contents.
