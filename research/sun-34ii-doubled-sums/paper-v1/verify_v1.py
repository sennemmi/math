#!/usr/bin/env python3
"""Verify the release files, historic Lean source digests and the run receipt."""
from argparse import ArgumentParser
from collections import Counter
import gzip
from hashlib import sha256
import os
from pathlib import Path, PurePosixPath
import re
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

PAPER = Path(__file__).resolve().parent
LOG_LF = "525c73a2c7d2bb51a562f27d104ca55fcfa4df76e6f70e408311ed2459fce057"
LOG_CRLF = "7fb80f24b160881639e9f008b201d79910740b29bb86a584cfca897e27949562"
N4 = "b97bf83e301e040c94f4cad095b28187d59318269fbc251b88e7bfb2db5d0a58"
N5 = "71ffe4828ee773b350311beb6f4512c765f8a373298b28b58963e4c705cca1b9"
FULL_CRLF = {"CubeCertificates.lean"}
LAST_CRLF = {"C34FiniteLopsided.lean", "C34PermutationCoupling.lean",
             "C34RainbowMatching.lean"}
STANDARD = frozenset({"propext", "Classical.choice", "Quot.sound"})
PASS = re.compile(r"\[PASS (\d+)/100\] ([A-Za-z0-9_]+) \([0-9.]+s\)")
AXIOM = re.compile(r"  \| '([^']+)' depends on axioms: \[([^\]]*)\]")
SUMMARY = "=== SUMMARY: 100/100 passed, 100 rebuilt, 0 failed, wall=152.2s ==="
UNSAFE = re.compile(
    r"\b(?:sorry|sorryAx|admit|native_decide|implemented_by)\b"
    r"|(?m:^\s*(?:private\s+)?(?:axiom|constant)\s)"
)


def must(condition, message):
    if not condition:
        raise ValueError(message)


def digest(data):
    return sha256(data).hexdigest()


def lf(data):
    return data.replace(b"\r\n", b"\n")


def contents(directory):
    paths = {}
    for path in directory.rglob("*"):
        name = path.relative_to(directory).as_posix()
        must(not path.is_symlink(), f"unexpected symlink: {name}")
        if path.is_file():
            paths[name] = path
    return paths


def read_manifest(path):
    entries = {}
    for line in path.read_text(encoding="ascii").splitlines():
        m = re.fullmatch(r"([0-9a-fA-F]{64})  ([A-Za-z0-9._/-]+)", line)
        must(m is not None, f"invalid checksum line in {path.name}")
        value, name = m.groups()
        parts = PurePosixPath(name)
        must(not parts.is_absolute() and ".." not in parts.parts and
             parts.as_posix() == name and name != "." and name not in entries,
             f"invalid or duplicate relative filename in {path.name}: {name}")
        entries[name] = value.lower()
    must(entries, f"empty checksum inventory: {path.name}")
    return entries


def paper_integrity():
    declared = read_manifest(PAPER / "SHA256SUMS.txt")
    paths = contents(PAPER)
    del paths["SHA256SUMS.txt"]  # A checksum manifest does not hash itself.
    must(set(declared) == paths.keys(),
         f"paper inventory differs: missing={sorted(declared.keys() - paths.keys())}, "
         f"unexpected={sorted(paths.keys() - declared.keys())}")
    for name, expected in declared.items():
        must(digest(paths[name].read_bytes()) == expected, f"paper hash mismatch: {name}")
    print(f"PASS paper-v1: {len(paths)} files match SHA256SUMS.txt")
    return paths


def source_provenance(root):
    historical = read_manifest(root / "LEAN_SHA256SUMS.txt")
    repo_bytes = read_manifest(PAPER / "evidence" / "LEAN_SOURCE_LF_SHA256SUMS.txt")
    paths = {name: path for name, path in contents(root / "lean").items()
             if name.endswith(".lean")}  # Historical exporters are not Lean sources.
    must(len(paths) == 100 and paths.keys() == historical.keys() == repo_bytes.keys()
         and all(re.fullmatch(r"[A-Za-z0-9_]+[.]lean", n) for n in paths),
         "Lean inventory mismatch (expected precisely 100 source filenames)")
    print_counts = {}
    for name, p in sorted(paths.items()):
        raw = p.read_bytes()
        canonical = lf(raw)
        must(b"\r" not in canonical and not canonical.startswith(b"\xef\xbb\xbf"),
             f"noncanonical Lean text: {name}")
        text = canonical.decode("utf-8", "strict")
        must(digest(canonical) == repo_bytes[name], f"LF source hash mismatch: {name}")
        must(not UNSAFE.search(text), f"unchecked Lean token in {name}")
        historic = canonical
        if name in FULL_CRLF:
            historic = canonical.replace(b"\n", b"\r\n")
        elif name in LAST_CRLF:
            must(canonical.endswith(b"\n"), f"no terminal newline in {name}")
            historic = canonical[:-1] + b"\r\n"
        must(digest(historic) == historical[name], f"historical Lean hash mismatch: {name}")
        print_counts[p.stem] = len(re.findall(r"(?m)^\s*#print axioms\s+\S+", text))
    print("PASS Lean sources: 100/100 LF hashes; 100/100 historical hashes "
          "(96 unchanged + 4 exact line-ending restorations)")
    return print_counts


def receipt_lines(log):
    rows = []
    for line in log.decode("utf-8", "strict").splitlines():
        if line.startswith(("[PASS ", "=== SUMMARY:")) or "depends on axioms:" in line:
            rows.append(line)
    return rows


def lean_receipt(root, print_counts, public):
    log = lf((root / "clean_cloud.log").read_bytes())
    normalized = (PAPER / "evidence" / "lean_receipt.txt").read_bytes()
    if not public:
        must(digest(log) == LOG_LF and digest(log.replace(b"\n", b"\r\n")) == LOG_CRLF,
             "full historical log hash mismatch")
        must(b"clean=1)" in log and b"error:" not in log.lower()
             and not UNSAFE.search(log.decode("utf-8", "strict")),
             "clean run not identified or unchecked proof/error in full historical log")
    else:
        must(log == normalized, "release-safe log differs from the supplied extraction")
    rows = receipt_lines(log)
    must(("\n".join(rows) + "\n").encode("utf-8") == normalized,
         "receipt extraction differs from the checked transcript")
    modules = []
    printed = Counter()
    frequencies = Counter()
    names = set()
    summary = 0
    for row in rows:
        if m := PASS.fullmatch(row):
            ordinal, module = m.groups()
            must(int(ordinal) == len(modules) + 1, "missing, duplicate or out-of-order pass")
            modules.append(module)
        elif m := AXIOM.fullmatch(row):
            name, dependency_str = m.groups()
            deps = tuple(dependency_str.split(", ")) if dependency_str else ()
            must(modules and name not in names and len(set(deps)) == len(deps)
                 and set(deps) <= STANDARD, f"unexpected axiom receipt for {name}")
            names.add(name)
            printed[modules[-1]] += 1
            frequencies[frozenset(deps)] += 1
        elif row == SUMMARY:
            summary += 1
        else:
            raise ValueError("invalid line in cleaned Lean receipt")
    must(rows[-1:] == [SUMMARY] and summary == 1, "missing or inconsistent Lean summary")
    must(len(modules) == len(set(modules)) == 100 and set(modules) == print_counts.keys(),
         "Lean receipt module inventory differs from Lean sources")
    must(all(printed[m] == print_counts[m] for m in modules) and len(names) == 87,
         "mismatched source directives or axiom receipts")
    expected = Counter({STANDARD: 83,
                        frozenset({"propext", "Quot.sound"}): 3,
                        frozenset({"propext"}): 1})
    must(frequencies == expected, "unexpected axiom dependency distribution")
    label = ("publication-safe transcript; no raw log in this mode" if public
             else "exact full historical log SHA-256 checked")
    print(f"PASS Lean receipt: 100/100 modules, 87/87 axiom receipts; {label}")


def replay():
    env = dict(os.environ, PYTHONHASHSEED="0")
    env.pop("PYTHONOPTIMIZE", None)
    with TemporaryDirectory(prefix=".replay.", dir=PAPER) as scratch:
        path = Path(scratch)
        fixture = PAPER / "evidence" / "replay"
        shutil.copytree(fixture, path, dirs_exist_ok=True)
        four = path / "n4_integer_proof.json"
        must(digest(four.read_bytes()) == N4, "n=4 proof digest mismatch")
        five = path / "n5_integer_proof.json"
        with gzip.open(PAPER / "evidence" / "n5_integer_proof.json.gz", "rb") as src:
            blob = src.read(34_978_517)
        must(len(blob) == 34_978_516 and digest(blob) == N5, "n=5 proof digest mismatch")
        five.write_bytes(blob)
        steps = (
            ("check_certificate.py", four.name), ("check_certificate.py", five.name),
            ("independent_checks.py",), ("r2_cube_check.py",), ("check_resampled.py",),
            ("r2_local.py",), ("r2_mixed_verify.py",), ("r2_periodic_audit.py",),
        )
        for step in steps:
            print("[replay]", " ".join(step), flush=True)
            subprocess.run([sys.executable, "-B", *step], cwd=path, env=env, check=True)
    print("PASS finite replays (including the unrestricted n=5 exact integer replay)")


def main():
    if not __debug__ or sys.flags.optimize:
        raise SystemExit("Use an unoptimized Python interpreter for this verification.")
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--lean-root", type=Path, default=PAPER.parent,
                        help="directory containing lean/, LEAN_SHA256SUMS.txt and clean_cloud.log")
    parser.add_argument("--public-receipt", action="store_true",
                        help="check the sanitized public transcript instead of the archived full log")
    parser.add_argument("--replay", action="store_true", help="also run the independent Python checks")
    args = parser.parse_args()
    try:
        paper_integrity()
        counts = source_provenance(args.lean_root)
        lean_receipt(args.lean_root, counts, args.public_receipt)
        if args.replay:
            replay()
    except (ValueError, OSError, subprocess.CalledProcessError) as exc:
        print(f"FAIL: {exc}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
