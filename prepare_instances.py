"""Build the two studies' zero-setup input files from upstream archives.
Only the files named in numeric/data/sources.csv are read from the ZIPs.
No external code is executed. Python 3.11+ standard library only.
"""
import argparse
import csv
import hashlib
import json
from pathlib import Path
import shutil
import tempfile
from urllib.request import urlopen
import zipfile

ROOT = Path(__file__).resolve().parent
ARCHIVES = {
    "wrqccc/FJSP-DRL": ("2cf81b13f5044451e78cf780f8fb3e7eeac054c1", "wang.zip"),
    "dmorill/FJSSP_SDST_Instances": ("0f42653bbf16dcc3220980c8b3fdd3b8f64ba1e6", "classic.zip"),
}


def require(test, key):
    if not test:
        raise ValueError(f"Input validation failed: {key}")


def digest(blob):
    return hashlib.sha256(blob).hexdigest()


def normalize(raw, info):
    """Read processing routes only. Drop SDST matrices and convert to zero-based IDs."""
    lines = [line.split() for line in raw.splitlines() if line.strip()]
    n, m = map(int, lines[0][:2])
    require((n, m) == (info["n"], info["m"]), info["file"])
    routes, ops = [], []
    for line in lines[1:1+n]:
        values = iter(map(int, line))
        size = next(values)
        routes.append([size, *range(len(ops), len(ops) + size)])
        for _ in range(size):
            count = next(values)
            modes = sorted((next(values) - 1, next(values)) for i in range(count))
            require(count and len(dict(modes)) == count, "duplicate or missing modes")
            require(all(0 <= k < m and w > 0 for k, w in modes), "machine or duration")
            ops.append([count] + [x for pair in modes for x in pair])
        require(not list(values), "job length")
    require(len(routes) == n, "number of jobs")
    rows = [[n, m, 0, len(ops)], [n, *range(n)], *routes, *ops, [0], [0]]
    return "".join(" ".join(map(str, row)) + "\n" for row in rows).encode("ascii")


def prepare(cache, dest, fetch):
    catalog = json.loads((ROOT / "catalog.json").read_bytes())
    keys = {k: sorted(v) for k, v in catalog.items()}
    with (ROOT / "numeric/data/sources.csv").open(encoding="utf-8-sig", newline="") as f:
        sources = list(csv.DictReader(f))
    files = {}
    for repo, (rev, basename) in ARCHIVES.items():
        archive = cache / basename
        if not archive.exists():
            if not fetch:
                raise FileNotFoundError(f"Place {basename} in {cache} or use --download")
            cache.mkdir(parents=True, exist_ok=True)
            url = f"https://codeload.github.com/{repo}/zip/{rev}"
            print("Downloading", url, flush=True)
            with tempfile.TemporaryDirectory(dir=cache) as tmp:
                temp = Path(tmp) / basename
                with urlopen(url, timeout=90) as request, temp.open("xb") as out:
                    shutil.copyfileobj(request, out)
                if not zipfile.is_zipfile(temp):
                    raise ValueError(f"Upstream did not serve a ZIP: {url}")
                temp.rename(archive)
        with zipfile.ZipFile(archive) as z:
            members = set(z.namelist())
            prefix = repo.split("/")[1] + "-" + rev + "/"
            for r in sources:
                if r["repository"] != repo:
                    continue
                require(r["commit"] == rev, "unexpected revision")
                path = r["path"]
                name = path if path in members else prefix + path
                require(z.getinfo(name).file_size < 25_000_000, "member size")
                raw = z.read(name)
                require(digest(raw) == r["raw_sha256"], path)
                study = r["study"]
                k = keys[study][int(r["routing"]) - 1]
                require(k not in files and k.replace("_", "").isalnum(), k)
                info = catalog[study][k]
                require(info["file"] == f"instances/{k}.txt", k)
                normalized = normalize(raw, info)
                require(digest(normalized) == info["sha"], k)
                files[k] = normalized
    require(len(files) == len(sources) == 632, "expected 632 unique inputs")
    dest.mkdir(parents=True, exist_ok=True)
    for k, data in files.items():
        p = dest / (k + ".txt")
        if p.exists():
            require(p.read_bytes() == data, f"existing file differs: {p}")
        else:
            with p.open("xb") as fh:
                fh.write(data)
    print(f"Verified {len(files)} original and normalized files (232 exact, 400 timed).")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--download", action="store_true", help="fetch missing upstream archives")
    parser.add_argument("--cache", type=Path, default=ROOT / "cache")
    parser.add_argument("--dest", type=Path, default=ROOT / "instances")
    args = parser.parse_args()
    prepare(args.cache.resolve(), args.dest.resolve(), args.download)
