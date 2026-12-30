"""Solve Study I and compare certified objectives with the numerical archive."""
import argparse
import csv
import itertools
import json
from pathlib import Path
import sys

if not __debug__:
    raise SystemExit("Run without -O. Calendar and bound validation require assertions.")
HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(HERE))

import ortools
from certify import certify
from routing import Shop, sha, state

COLUMNS = ("group", "routing", "family", "window", "due_factor", "crossing", "menu",
           "weight", "duration", "bound", "CONT", "STBY", "BSTR", "IMM", "COM", "APP")
ARMS = COLUMNS[10:] + ("GLOB",)


def self_test():
    # The regular jobs on machine 1 run in order. A common timer cannot
    # block machine 0 at 0 and retain the short first job on machine 1.
    toy = Shop([[{0: 10}], [{1: 2}], [{1: 8}], [{0: 1}, {1: 1}]],
               {(0, 0): (0, 0, 10), (1, 0): (1, 0, 2), (2, 0): (1, 2, 10)},
               [10, 2, 10, 6], [1, 1, 1, 8], 2)
    vals, witness = certify("constructed", (toy, 0, 0, 4, None), 4, 2)
    assert [vals[m] for m in ARMS] == [48, 17, 9, 17, 17, 9, 9]
    assert vals["menu"] == vals["crossing"] == 2
    assert witness["regimes"]["APP"]["thresholds"] == [0, 2]
    empty = Shop([[{0: 1}], [{0: 1}]], {(0, 0): (0, 0, 1)}, [1, 4], [1, 8], 1)
    zero, _ = certify("empty", (empty, 1, 2, 3, 0), 4, 2)
    assert all(zero[m] == 0 for m in ARMS) and zero["menu"] == 0
    print(json.dumps(dict(self_test="PASS", ortools=ortools.__version__,
                          constructed=vals, empty=zero), indent=2))


def read_reference(path):
    rows = {}
    with path.open(encoding="utf-8-sig", newline="") as src:
        for row in csv.DictReader(src):
            k = (int(row["routing"]), float(row["window"]), float(row["due_factor"]))
            if k in rows:
                raise ValueError(f"Duplicate archive row {k}")
            rows[k] = row
    return rows


def compare(row, reference):
    key = row["routing"], row["window"], row["due_factor"]
    expected = reference[key]
    differences = {}
    for field in COLUMNS:
        val = row[field]
        if type(val)(expected[field]) != val:
            differences[field] = [val, expected[field]]
    expected_glob = min(int(expected[x]) for x in ("CONT", "STBY", "BSTR"))
    if expected_glob != row["GLOB"]:
        differences["GLOB"] = [row["GLOB"], expected_glob]
    return differences


def dump(path, value):
    with path.open("x", encoding="utf-8") as target:
        json.dump(value, target, separators=(",", ":"), ensure_ascii=False)
        target.write("\n")


def solve_one(task):
    key, info, width, rho, group, routing, out = task
    current = state(info, width, rho)
    totals, witness = certify(key, current, width, rho)
    witness["input_sha256"] = info["sha"]
    witness["routing"] = routing
    witness["group"] = group
    dump(out / "states" / f"{routing}.{width}.{rho}.json", witness)
    return dict(group=group, routing=routing, family=info["family"],
                window=width / 4, due_factor=rho / 2, **totals)


def run(args):
    catalog_path = ROOT / "catalog.json"
    library = json.loads(catalog_path.read_text(encoding="utf-8-sig"))["exact"]
    ids = {k: i for i, k in enumerate(sorted(library), 1)}
    grps = {g: i for i, g in enumerate(sorted({v["group"] for v in library.values()}), 1)}
    selected = sorted(library) if args.all else [args.key]
    if not selected or any(k not in library for k in selected):
        raise SystemExit("Choose a valid key from the exact section of catalog.json.")
    for k in selected:
        path = ROOT / library[k]["file"]
        if not path.is_file():
            raise SystemExit(f"Missing normalized routing {path.name}. Prepare instances first.")
        if sha(path) != library[k]["sha"]:
            raise SystemExit(f"Normalized routing digest mismatch for {k}.")
    archive = ROOT / "numeric" / "data" / "exact_values.csv"
    reference = None if args.no_compare else read_reference(archive)
    widths = (args.width_code,) if args.width_code else (1, 4, 8)
    rhos = (args.rho_code,) if args.rho_code else (2, 3)
    out = args.output.resolve()
    out.mkdir(parents=True, exist_ok=False)
    (out / "states").mkdir()
    tasks = [(k, library[k], w, r, grps[library[k]["group"]], ids[k], out)
             for k, w, r in itertools.product(selected, widths, rhos)]
    pool = None
    if args.workers > 1:
        from concurrent.futures import ProcessPoolExecutor
        pool = ProcessPoolExecutor(max_workers=args.workers)
    differences = []
    n = 0
    try:
        results = pool.map(solve_one, tasks) if pool else map(solve_one, tasks)
        with (out / "exact_values.csv").open("x", newline="", encoding="utf-8") as target:
            writer = csv.DictWriter(target, fieldnames=COLUMNS + ("GLOB",))
            writer.writeheader()
            for row in results:
                writer.writerow(row)
                n += 1
                if reference is not None:
                    diff = compare(row, reference)
                    if diff:
                        differences.append(dict(routing=row["routing"], window=row["window"],
                                                due_factor=row["due_factor"], differences=diff))
                if n % 30 == 0:
                    print(f"Certified {n}/{len(tasks)} states", flush=True)
    finally:
        if pool:
            pool.shutdown(wait=True, cancel_futures=True)
    assert n == len(tasks)
    if args.all and reference is not None:
        covered = {(i, w / 4, r / 2) for i in ids.values() for w in widths for r in rhos}
        expected = {k for k in reference if k[1] in [w / 4 for w in widths]
                    and k[2] in [r / 2 for r in rhos]}
        if covered != expected:
            raise ValueError("Archive and catalog cover different states.")
    verdict = "not_requested" if reference is None else ("mismatch" if differences else "match")
    summary = dict(certified=n, comparison=verdict, mismatches=differences,
                   ortools=ortools.__version__, python=sys.version.split()[0],
                   catalog_sha256=sha(catalog_path),
                   reference_sha256=sha(archive) if reference is not None else None)
    dump(out / "summary.json", summary)
    print(f"Certified {n} states. Archive comparison = {verdict}.")
    return int(bool(differences))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument("--key", help="One catalog key, for example HE01.")
    group.add_argument("--all", action="store_true", help="All 232 Study I routings.")
    group.add_argument("--self-test", action="store_true", help="Only two constructed fixtures.")
    parser.add_argument("--output", type=Path, help="A new directory for calendars and costs.")
    parser.add_argument("--width-code", type=int, choices=(1, 4, 8))
    parser.add_argument("--rho-code", type=int, choices=(2, 3))
    parser.add_argument("--workers", type=int, default=1, choices=range(1, 5))
    parser.add_argument("--no-compare", action="store_true", help="Skip reading the archive.")
    args = parser.parse_args()
    if args.self_test:
        self_test()
        return 0
    if args.output is None:
        parser.error("--output is required when solving catalog instances")
    return run(args)


if __name__ == "__main__":
    raise SystemExit(main())

