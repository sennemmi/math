"""Audit a Colab Lean receipt (offline, standard-library only); never invokes Lean.

Usage: python d1219_check_clean_receipt.py build.log --status build.log.status \
  --theorem DensePrime.SignedInterval.rainbow --exact-three
The --status argument can be omitted only if the log itself includes the DONE status.
"""
from __future__ import annotations

import argparse
import hashlib
import re
from pathlib import Path

ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def read(path: Path) -> str:
    data = path.read_bytes()
    return data.decode("utf-16" if data.startswith((b"\xff\xfe", b"\xfe\xff")) else "utf-8-sig")


def check(log: str, status: str, targets: list[str], exact_three: bool) -> tuple[int, dict]:
    def require(test, why):
        if not test:
            raise ValueError(why)

    require(re.search(r"^DONE\s+EXIT_CODE=0\b", status, re.M), "missing DONE EXIT_CODE=0")
    require(re.search(r"^EXIT_CODE=0\s*$", log, re.M), "missing successful tool exit")
    require(re.search(r"\bclean=1\b", log), "not a clean build")
    summaries = re.findall(r"^=== SUMMARY: (\d+)/(\d+) passed, (\d+) rebuilt, (\d+) failed,", log, re.M)
    require(len(summaries) == 1, "expected one complete build summary")
    n, total, rebuilt, failed = map(int, summaries[0])
    require(n > 0 and n == total == rebuilt and failed == 0, "not all modules rebuilt successfully")
    require(not re.search(r"^\[FAIL\]|\bsorryAx\b|declaration uses [`']sorry[`']", log, re.M), "failed module or placeholder axiom")
    flat = re.sub(r"\r?\n\s*\|\s*", " ", log)
    results = {}
    for name, raw in re.findall(r"'([^'\r\n]+)' depends on axioms:\s*\[([^\]]*)\]", flat):
        values = {v.strip() for v in raw.split(",") if v.strip()}
        require(values <= ALLOWED, "unapproved axiom on " + name + ": " + str(sorted(values - ALLOWED)))
        require(name not in results or values == results[name], "inconsistent repeated axiom report for " + name)
        results[name] = values
    for name in re.findall(r"'([^'\r\n]+)' does not depend on any axioms", flat):
        require(name not in results or not results[name], "inconsistent repeated axiom report for " + name)
        results[name] = set()
    for target in targets:
        require(target in results, "no #print axioms for " + target)
        require(not exact_three or results[target] == ALLOWED, "target does not list exactly the three permitted axioms: " + target)
    return n, results


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("log", type=Path)
    ap.add_argument("--status", type=Path)
    ap.add_argument("--theorem", action="append", required=True)
    ap.add_argument("--exact-three", action="store_true")
    args = ap.parse_args()
    log = read(args.log)
    try:
        n, reports = check(log, read(args.status) if args.status else log, args.theorem, args.exact_three)
    except ValueError as err:
        ap.exit(1, "REJECT: " + str(err) + "\n")
    print(f"ACCEPT: {n}/{n} rebuilt, {len(reports)} axiom reports; log SHA-256 {hashlib.sha256(args.log.read_bytes()).hexdigest()}")
    for target in args.theorem:
        print(target + ": " + ", ".join(sorted(reports[target])))


if __name__ == "__main__":
    main()
