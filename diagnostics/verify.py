"""Recalculate the published diagnostics from local CSV records. Python 3.9+."""
import argparse
import csv
import json
from collections import Counter, defaultdict
from itertools import product
from pathlib import Path

HERE = Path(__file__).resolve().parent
STATES = set(product(("0.25", "1.0", "2.0"), ("1.0", "1.5")))
BUDGETS = (10, 50, 200)
METHODS = set("AKERUN")


def rows(file):
    with file.open("r", encoding="utf-8-sig", newline="") as stream:
        yield from csv.DictReader(stream)


def check(ok, context):
    if not ok:
        raise ValueError(f"Invalid or inconsistent record: {context}")


def state_id(row, unit):
    return int(row[unit]), row["window"], row["due_factor"]


def check_exact(numeric):
    states = defaultdict(dict)
    regimes = set("CONT IMM APP STBY BSTR COM".split())
    routes = Counter()
    positive = Counter()
    for row in rows(HERE / "exact_bounds.csv"):
        key = state_id(row, "routing")
        arm = row["regime"]
        cost = int(row["feasible"])
        check(arm in regimes and arm not in states[key], (key, arm))
        check(0 <= cost == int(row["lower"]), (key, arm, "bound"))
        check(0 <= int(row["crossing"]) <= int(row["window_ops"]), key)
        states[key][arm] = row
        route = row["route"]
        check(route in ("reuse", "one_timer", "SANDWICH", "OPTIMAL"), row)
        check(bool(row["source"]) == (route in ("reuse", "one_timer")), row)
        routes[route] += 1
        if cost > 0 and route == "SANDWICH":
            positive[arm] += 1

    expected = {(i, w, d) for i in range(1, 233) for w, d in STATES}
    check(set(states) == expected, "Study I grid")
    empty = zero = 0
    for key, records in states.items():
        check(set(records) == regimes, key)
        check(len({(r["window_ops"], r["crossing"]) for r in records.values()}) == 1, key)
        cost = {a: int(r["feasible"]) for a, r in records.items()}
        check(cost["CONT"] >= cost["IMM"] >= cost["COM"] >= cost["APP"], key)
        check(cost["STBY"] >= cost["BSTR"] >= cost["APP"], key)
        for arm, r in records.items():
            if r["source"] in regimes:
                check(cost[r["source"]] == cost[arm], (key, arm, "source"))
            if arm in ("STBY", "BSTR") and r["route"] == "SANDWICH":
                check(cost[arm] == cost["APP"], (key, arm, "APP lower bound"))
            if arm == "COM" and r["route"] == "one_timer":
                check(r["source"] == "APP", key)
        if int(records["CONT"]["window_ops"]) == 0:
            empty += 1
            check(len(set(cost.values())) == 1, (key, "different cost on empty window"))
            if records["CONT"]["route"] == "SANDWICH" and cost["CONT"] == 0:
                check(all(r["route"] in ("SANDWICH", "reuse", "one_timer") for r in records.values()), key)
                zero += 1
    check(zero == 67 and positive == {"BSTR": 4, "STBY": 5}, "Study I bound matches")
    if numeric:
        for r in rows(numeric / "exact_values.csv"):
            key = state_id(r, "routing")
            check(key in expected, key)
            expected.remove(key)
            check(all(states[key][a]["feasible"] == r[a] for a in regimes), key)
            check(states[key]["CONT"]["crossing"] == r["crossing"], key)
        check(not expected, "missing Study I costs")
    return dict(states=len(states), regime_records=sum(routes.values()), by_route=dict(routes),
                empty_window_states=empty, empty_window_zero_direct=zero,
                positive_direct_fixed_prefix_records=dict(positive))


def check_moves():
    fields = "removed endpoints positions cyclic legal promoted lost".split()
    groups = defaultdict(set)
    totals = Counter()
    for row in rows(HERE / "move_checks.csv"):
        suite, case = row["suite"], int(row["case"])
        check(case not in groups[suite], row)
        groups[suite].add(case)
        z = {k: int(row[k]) for k in fields}
        check(min(z.values()) >= 0 and z["positions"] == z["legal"] + z["cyclic"], row)
        check(z["promoted"] <= z["removed"] and z["lost"] <= z["legal"], row)
        totals.update(z)
    check(groups == {k:set(range(1, n+1)) for k, n in [("tiny",99), ("mapped",1392), ("stress",576)]},
          "move check coverage")
    check([totals[k] for k in fields] == [30076,1087120,672474,270165,402309,234,12272], "move counts")
    return dict(rows_by_suite={k:len(v) for k,v in groups.items()}, **totals)


def linked_costs(numeric, slabs):
    seen = set()
    for line in rows(numeric / "timed_values.csv"):
        key = (*state_id(line, "group"), int(line["ms"]))
        a = line["arm"]
        check(key in slabs and a in METHODS and (key, a) not in seen, (key, a))
        seen.add((key, a))
        r = slabs[key][a if a in slabs[key] else "N"]
        check(line["source_arm"] == r["arm"], (key, a, "reuse"))
        common = "family size packets signed_us returned_us baseline receipt crossing".split()
        if a in "AU" and a == r["arm"]:
            common.extend(["first_cost", "first_mask", "rounds"])
        check(all(line[x] == r[x] for x in common), (key, a, "numeric columns"))
        late = int(r["returned_us"]) >= 1000 * key[-1]
        check(int(line["late"]) == late and int(line["append"]) == (r["packets"] == "0"), (key, a))
        check(int(line["improved"]) == int(r["packets"]) - int(r["insert"]), (key, a))
        check(line["strict"] == r["baseline" if late else "receipt"], (key, a, "strict"))
    check(len(seen) == len(slabs) * len(METHODS), "missing Study II scores")


def primary_saving(slabs):
    costs = {a:sum(int(s[a if a in s else "N"]["receipt"]) for s in slabs) for a in "AKER"}
    return min(100 * (costs[a] - costs["A"]) / costs[a] for a in "KER")


def check_timed(numeric):
    slabs = defaultdict(dict)
    designs = {}
    late_by_arm = Counter()
    late_fallback = Counter()
    startup = Counter(no_model=0, model_only=0, solver_invoked=0)
    runs = accepted = inserted = later = changed = no_packet = 0
    for r in rows(HERE / "timed_runs.csv"):
        group, w, d = state_id(r, "group")
        size, family, ms = int(r["size"]), r["family"], int(r["ms"])
        check(designs.setdefault(group, (size, family)) == (size, family), group)
        key, arm = (group, w, d, ms), r["arm"]
        check(arm in METHODS and arm not in slabs[key], (key, arm))
        slabs[key][arm] = r
        cap = 1000 * ms
        packets, first = int(r["packets"]), int(r["insert"])
        stamp, app, end = (int(r[t]) for t in ("signed_us", "append_us", "returned_us"))
        baseline, cost = int(r["baseline"]), int(r["receipt"])
        check(0 <= cost <= baseline and 0 <= app <= end and 0 <= stamp < cap and stamp <= end, r)
        check(packets >= 0 and first == int(packets > 0), r)
        check((packets > first) == (cost < baseline), r)
        if not packets:
            no_packet += 1
            check(ms == 10 and stamp == 0 and cost == baseline, r)
        else:
            check(app <= stamp and stamp > 0, r)
        if app >= cap:
            check(packets == 0, r)
            late_fallback[arm] += 1
        if end >= cap:
            late_by_arm[arm] += 1
            changed += int(cost != baseline)
        runs += 1
        accepted += packets
        inserted += first
        later += packets - first
        if arm == "R":
            if r["solver_us"]:
                check(r["setup_us"] and r["stage"] in ("UNKNOWN", "FEASIBLE", "OPTIMAL"), r)
                check(0 <= int(r["setup_us"]) <= int(r["solver_us"]) <= end, r)
                status = "solver_invoked"
            elif r["setup_us"]:
                check(r["stage"] == "NO_TIME" and 0 <= int(r["setup_us"]) <= end, r)
                status = "model_only"
            else:
                check(not r["stage"], r)
                status = "no_model"
            if (size, family, ms) == (40, "S1", 10):
                startup[status] += 1
        else:
            check(not any(r[x] for x in ("stage", "setup_us", "solver_us")), r)
        if arm in "AU":
            check(cost <= int(r["first_cost"]) <= baseline and int(r["rounds"]) >= 0, r)
    check(Counter(designs.values()) == {k:100 for k in product((20,40), ("S1","S2"))}, "family sizes")
    check(set(slabs) == {(g,w,d,ms) for g in range(1,401) for w,d in STATES for ms in BUDGETS},
          "Study II grid")
    cells = defaultdict(list)
    empty = 0
    for (group,w,d,ms), data in slabs.items():
        check(len({r["crossing"] for r in data.values()}) == 1, group)
        cross = int(data["N"]["crossing"])
        check(0 <= cross <= 10 and set(data) == (METHODS if cross else {"N","R"}), group)
        empty += int(cross == 0)
        cells[(*designs[group],ms)].append(data)

    checks = []
    ratios = []
    for (size,family,ms), block in sorted(cells.items()):
        check(len(block) == 600, (size,family,ms))
        matched = [s for s in block if int(s["N"]["crossing"]) and
                   all(s["A"][k] == s["U"][k] for k in ("baseline","first_cost","first_mask"))]
        a,u = [sum(int(s[arm]["rounds"]) for s in matched) for arm in ("A","U")]
        ratio = a / u
        if ms in (50,200):
            ratios.append(ratio)
        clean = [s for s in block if all(int(r["packets"]) > 0 for r in s.values())]
        checks.append(dict(size=size, family=family, ms=ms, matched=len(matched),
                           A_rounds=a, U_rounds=u, ratio=round(ratio,8),
                           excluded=len(block)-len(clean), full_pct=round(primary_saving(block),8),
                           without_fallback_pct=round(primary_saving(clean),8)))
        if (size,family,ms) == (40,"S1",10):
            check(len(clean)==591 and round(primary_saving(block),2)==3.16
                  and round(primary_saving(clean),2)==0.33, "fallback sensitivity")
    check((runs,empty,accepted,inserted,later,no_packet)==(38592,1152,389813,38575,351238,17),
          "actual runs and deliveries")
    check(late_fallback=={"N":2,"U":1,"R":2}, "late fallback checks")
    check(sum(late_by_arm.values())==2275 and late_by_arm["R"]==1610 and changed==639, "strict return")
    check(startup=={"no_model":9,"model_only":591,"solver_invoked":0}, "R startup")
    check(len(ratios)==8 and [round(x,2) for x in (min(ratios),max(ratios))]==[1.26,1.58], "scan ratios")
    if numeric:
        linked_costs(numeric, slabs)
    return dict(slabs=len(slabs), score_rows=6*len(slabs), actual_runs=runs,
                no_crossing_slabs=empty, reused_rows=4*empty, packets=accepted,
                initial_insertion=inserted, subsequent_improvements=later,
                no_packet=no_packet, fallback_check_late=sum(late_fallback.values()),
                fallback_check_late_by_arm=dict(late_fallback), late_returns=sum(late_by_arm.values()),
                late_returns_by_arm=dict(late_by_arm), strict_score_changes=changed,
                R_40_S1_10ms=dict(startup), ratio_50_200=[round(min(ratios),2),round(max(ratios),2)],
                cells=checks)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--numeric", type=Path, help="Also compare against a numeric/data directory.")
    args = parser.parse_args()
    summary = dict(exact=check_exact(args.numeric), moves=check_moves(), timed=check_timed(args.numeric))
    print(json.dumps(summary, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
