# Recalculating the numerical results

Run the commands in the [root instructions](../README.md). The archived CSVs in `data/` use independent routing and group IDs for the two studies. Costs and timestamps refer to simulated scheduling experiments. No data are read from the solver directories.

## Verification map

* `check_values.py` recomputes group means, savings, paired intervals, regular and rush costs, deadline sensitivity and subgroup counts. It checks the reference summaries and writes `checks/verified.json` and CSV tables. Repeating the command replaces those outputs.
* `verify_intervals.py` resamples the original score rows in batches. It prints the three-opponent minimum (KER), four-opponent minimum (KERU) and the direct comparison with U for both delivery rules. The 240 checks against `reference/endpoints.csv` cover ordinary limits for all three contrasts and adjusted limits for KER and U in 24 cells including both scoring rules. A discrepancy of at least 1e-10 percentage points fails the check.
* `draw_figures.py` writes three figures to `figures/` in PDF, SVG and PNG. The CSV extracts and `style.json` specify the data and palette. Rendering can vary with fonts and software versions.
* [Diagnostics](../diagnostics/README.md) provide separate bound and delivery accounting. [Source mappings](data/sources.csv) give the upstream revision, relative path, SHA-256 and zero-based regular job copied for the rush order.

## Exact study

`exact_values.csv` contains six states per routing. The six cost columns are defined in the [regime table](../exact/README.md). GLOB takes the statewise minimum of CONT, STBY and BSTR. The Hurink variants HE, HR and HV of a base instance share a group. M denotes Brandimarte. S1 and S2 refer to two benchmark families from one source. States and routings are averaged within groups before equal weighting across the 212 groups.

In both studies, window multiplies the mean incumbent processing time and due_factor multiplies the fastest rush processing time. Crossing counts operations that can be held and would straddle deployment. Menu is the minimum preset time count required to cover arbitrary subsets of these operations while preserving short starts. Weight and duration are the two factors in the loss bound. The two shares of savings are (CONT − GLOB)/(CONT − APP) and (GLOB − COM)/(GLOB − APP), using unrounded means.

`rights.csv` contains group-resampled estimates and counts of strictly benefiting states. `dispatch.csv` records only activities intersecting the selected plotting window and machines. N, W and R in this illustration refer to CONT, STBY and APP. `example_costs.csv` decomposes the selected calendars under two rush due dates. The example comes from `data/SD1/10x5/3213_10j_5m.fjs` in the Wang repository.

## Timed study

`timed_values.csv` records all six methods at each state and time limit. A uses the implicit representation with specialized evaluation. K locks a mask, E can revisit the mask, R uses CP-SAT, U uses the same representation as A with generic evaluation, and N continues all starts. When there are no controllable crossings, A, K, E and U share the N trajectory. Count actual executions using rows with matching arm and source_arm.

Receipt denotes callback delivery. Strict uses whole-function return. Regular is unweighted regular tardiness and rush includes the factor eight. The baseline is a timely common insertion or the standing append action. Late marks a missed return deadline, append records fallback, and improved counts accepted improvements after insertion. Signed and returned timestamps are in microseconds. An absent receipt has signed_us equal to zero. First_cost and first_mask describe the first stage, rounds counts scans entered, and inspected marks two routings used for interface checks.

`mean_costs.csv` and `paired_checks.csv` supply reference means and paired differences. Component changes use A minus reference. Positive savings mean lower cost for A. Savings equal 100 times the difference in means divided by the reference mean. `deadlines.csv` gives the minimum savings against K, E and R. Each draw takes a fresh minimum over the same jointly resampled instances.

## Statistical conventions

The two studies use 20,000 paired percentile bootstrap draws with NumPy PCG64 seeds 2026123012 and 2026123013 respectively. Study II keeps all six states together for each routing and samples among 100 routings per size and family. The intervals quantify variability across these instances. They do not measure repeated-seed or hardware variability.

See `checks/joint.csv`, `single.csv` and `components.csv` for the primary comparison, direct comparisons and cost decomposition. `without_two.csv` excludes the two interface-check routings. `diagnostics.csv` checks fallback sensitivity and scan ratios. `short_windows.csv` leaves a joint percentage undefined if any required denominator is zero. All contrasts use full precision before rounding.
