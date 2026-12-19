"""Audit the archived Lean sources and the publication-safe transcript."""
from collections import Counter
from hashlib import sha256
from pathlib import Path, PurePosixPath
import re

PAPER = Path(__file__).resolve().parent.parent
LOG_LF = "525c73a2c7d2bb51a562f27d104ca55fcfa4df76e6f70e408311ed2459fce057"
LOG_CRLF = "7fb80f24b160881639e9f008b201d79910740b29bb86a584cfca897e27949562"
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



def supplement():
    directory = PAPER / "evidence" / "supplement"
    hashes = read_manifest(directory / "SOURCES.txt")
    sources = {p.name: p for p in directory.glob("*.lean")}
    must(sources.keys() == hashes.keys() and len(hashes) == 6, "supplement inventory")
    by_module = {}
    for name, p in sources.items():
        raw = p.read_bytes()
        must(digest(raw) == hashes[name], "supplement source mismatch")
        text = raw.decode("utf8")
        # "constant" is a proof field of Reps, with no declaration name after it.
        scan = text
        if name == "CGenFiniteSupport.lean":
            scan, n = re.subn(r"(?m)^  constant : ", "  fieldName : ", text)
            must(n == 1, "Reps field changed")
        must(not UNSAFE.search(scan), "unexpected declaration in supplement")
        by_module[p.stem] = re.findall(r"(?m)^\s*#print axioms\s+(\S+)", text)
    lines = (directory / "receipt.txt").read_text(encoding="utf8").splitlines()
    must(lines[-2:] == ["=== SUMMARY: 6/6 passed, 6 rebuilt, 0 failed, wall=7.6s ===",
                         "EXIT_CODE=0"], "supplement result")
    order, names = [], set()
    for line in lines[:-2]:
        if hit := re.fullmatch(r"\[PASS (\d+)/6\] (\w+) \([0-9.]+s\)", line):
            index, module = hit.groups()
            must(int(index) == len(order)+1 and module not in order
                 and module in by_module, "supplement pass")
            order.append(module)
        else:
            hit = AXIOM.fullmatch(line)
            must(hit and order, "invalid axiom record")
            name, deps = hit.groups()
            must(name not in names and frozenset(deps.split(", ")) <= STANDARD,
                 "bad axiom list")
            names.add(name)
            must(by_module[order[-1]].pop(0) == name.split(".")[-1],
                 "supplement source/receipt mismatch")
    must(len(order) == 6 and len(names) == 17 and not any(by_module.values()),
         "missing supplement records")
    print("PASS separate Lean supplement: 6 sources, 17 axiom receipts")


def combined(root):
    directory = PAPER / "evidence" / "combined"
    hashes = read_manifest(directory / "SOURCES.txt")
    direct = {p.name for p in directory.glob("*.lean")}
    must(len(hashes) == 82 and len(direct) == 55 and direct <= hashes.keys(),
         "combined inventory")
    by_module = {}
    shared = Counter()
    for name, h in hashes.items():
        paths = (root/"lean"/name, PAPER/"evidence"/"supplement"/name, directory/name)
        i = next(i for i, p in enumerate(paths) if p.is_file())
        shared[i] += 1
        raw = lf(paths[i].read_bytes())
        must(digest(raw) == h, "combined source mismatch: "+name)
        text = raw.decode("utf8")
        must(not UNSAFE.search(text), "unexpected declaration: "+name)
        by_module[Path(name).stem] = [s.split(".")[-1] for s in
                                     re.findall(r"(?m)^\s*#print axioms\s+(\S+)", text)]
    must(shared == {0:25, 1:2, 2:55}, "combined source overlap")
    lines = (directory / "receipt.txt").read_text(encoding="utf8").splitlines()
    must(lines[-2:] == ["=== SUMMARY: 82/82 passed, 82 rebuilt, 0 failed, wall=103.7s ===",
                         "EXIT_CODE=0"], "combined result")
    order, names = [], set()
    for line in lines[:-2]:
        if hit := re.fullmatch(r"\[PASS (\d+)/82\] (\w+) \([0-9.]+s\)", line):
            index, module = hit.groups()
            must(int(index) == len(order)+1 and module not in order and
                 module in by_module, "combined module mismatch")
            order.append(module)
        else:
            hit = AXIOM.fullmatch(line)
            must(hit and order, "invalid combined record")
            name, deps = hit.groups()
            must(name not in names and frozenset(deps.split(", ")) <= STANDARD,
                 "invalid combined dependencies")
            names.add(name)
            must(by_module[order[-1]].pop(0) == name.split(".")[-1],
                 "combined source/receipt mismatch")
    must(len(order) == 82 and len(names) == 116 and not any(by_module.values()),
         "missing combined records")
    from itertools import combinations
    def shapes(m):
        return {"".join(map(str, min(tuple(sorted((x+t)%m for x in s)) for t in range(m))))
                for k in range(1,m) for s in combinations(range(m), k)}
    for m, count in ((6,12), (8,34)):
        required = {f"Sun34.PaperC.Tables.T{m}X{s}.positive" for s in shapes(m)}
        must(len(required) == count and required <= names, "missing positive theorem")
    print("PASS combined Lean archive: 82 sources, 116 axiom receipts, 46 positive shapes")


def five():
    """Verify the separate five-point dependency closure and its original reports."""
    directory = PAPER / "evidence" / "five"
    files = directory / "SOURCES.txt"
    log = directory / "receipt.txt"
    must((directory / "lean-toolchain").read_text().strip() == "leanprover/lean4:v4.33.1",
         "unexpected five-point toolchain")
    must(digest(files.read_bytes()) == "fa38c4b6b2773cebf18dd9750a4347dcd0971ef6045578577c5827e560e9a090",
         "five-point source inventory changed")
    must(digest(log.read_bytes()) == "8237bbe1b3e61aa5b7e53bbbc85517490d72a6a633cc50752f0a8c710f7e108f",
         "five-point transcript changed")
    hashes = read_manifest(files)
    actual = {f"lean/{p.name}" for p in (directory / "lean").glob("*.lean")}
    must(len(hashes) == 111 and hashes.keys() == actual, "five-point inventory")
    reports, imports = {}, {}
    for name, h in hashes.items():
        path = directory / name
        raw = path.read_bytes()
        must(digest(raw) == h, f"five-point module hash differs: {name}")
        source = raw.decode("utf8")
        must(not UNSAFE.search(source), f"unexpected declaration in {name}")
        reports[path.stem] = [q.split(".")[-1] for q in
                              re.findall(r"(?m)^\s*#print axioms\s+(\S+)", source)]
        imports[path.stem] = {q for q in re.findall(r"(?m)^import +([.\w]+)", source)
                              if not q.startswith("Mathlib.")}
    seen = set()
    todo = ["CGenFiveComplete"]
    while todo:
        module = todo.pop()
        if module in seen:
            continue
        must(module in imports, f"missing local import {module}")
        seen.add(module)
        todo.extend(imports[module])
    must(len(seen) == 111, "unused dependency in five-point archive")

    rows = log.read_text(encoding="utf8").splitlines()
    must(rows[-2:] == ["=== SUMMARY: 111/111 passed, 111 rebuilt, 0 failed, wall=866.7s ===",
                       "EXIT_CODE=0"], "five-point build status")
    order, printed = [], {}
    for line in rows[:-2]:
        if m := re.fullmatch(r"\[PASS (\d+)/111\] (\w+) \([0-9.]+s\)", line):
            index, module = m.groups()
            must(int(index) == len(order)+1 and module not in order and
                 module in seen and imports[module] <= set(order), "five-point pass order")
            order.append(module)
            continue
        if m := AXIOM.fullmatch(line):
            name, deps = m.groups()
            dependencies = frozenset(deps.split(", "))
        elif m := re.fullmatch(r"  \| '([^']+)' does not depend on any axioms", line):
            name, dependencies = m.group(1), frozenset()
        else:
            raise ValueError("unknown five-point transcript line")
        must(order and name not in printed and dependencies <= STANDARD,
             "unexpected five-point dependency")
        must(reports[order[-1]] and reports[order[-1]].pop(0) == name.split(".")[-1],
             "five-point source/transcript mismatch")
        printed[name] = dependencies
    must(set(order) == seen and len(printed) == 102 and not any(reports.values()),
         "missing five-point records")
    must({n for n, deps in printed.items() if not deps} ==
         {"Sun34.PaperC.DAG.others_separate"}, "zero-axiom output missing")
    for final in ("five", "five_labelled"):
        must(printed.get("Sun34.PaperC.Five." + final) == STANDARD, "final theorem receipt")
    print("PASS five-point archive: 111 modules, 102 axiom reports (one empty), both final statements")


if __name__ == "__main__":
    root = PAPER if (PAPER / "lean").is_dir() else PAPER.parent
    lean_receipt(root, source_provenance(root), (PAPER / "lean").is_dir())
    supplement()
    combined(root)
    five()
