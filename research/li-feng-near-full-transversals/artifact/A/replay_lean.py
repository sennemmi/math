"""Replay the archived module bodies plus AClient in two shared import contexts.

Run under lake env in the pinned Mathlib checkout, passing the historical
archive as the only argument. Output is a text transcript on stdout.
"""
from graphlib import TopologicalSorter
from hashlib import sha256
from io import BytesIO
import os
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory
from zipfile import ZipFile

ARCHIVE_SHA256 = "35474a8a12926e4fa1ae029e0bc0c148c4dcaba39b37dd7550a7ba67ad496c79"
MATHLIB_COMMIT = "0df444a360eaa60ab8c11dca51a86af692955474"
ROOT = "DensePrimeEffectiveNearFull"
IMPORT = re.compile(r"(?m)^import[ \t]+([^\s]+)[ \t]*$")
STANDARD = {"propext", "Classical.choice", "Quot.sound"}


def check_mathlib(stage):
    """Record the checkout used by lake env, without exposing local paths."""
    root = Path(subprocess.check_output(
        ["git", "rev-parse", "--show-toplevel"], text=True).strip()).resolve()
    head = subprocess.check_output(["git", "rev-parse", "HEAD"], text=True).strip()
    changes = subprocess.check_output(
        ["git", "status", "--porcelain=v1", "--untracked-files=all"])
    print(f"Mathlib {stage} HEAD", head)
    print(f"Mathlib {stage} worktree", "dirty" if changes else "clean",
          "(git status --porcelain=v1 --untracked-files=all)", flush=True)
    if head != MATHLIB_COMMIT or changes:
        raise RuntimeError("Expected a clean checkout of the pinned Mathlib commit.")
    paths = [Path(s).resolve() for s in os.environ.get("LEAN_PATH", "").split(os.pathsep) if s]
    providers = [p for p in paths if (p / "Mathlib.olean").is_file() or (p / "Mathlib").is_dir()]
    if providers != [(root / ".lake/build/lib/lean").resolve()] or not (
            providers[0] / "Mathlib.olean").is_file():
        raise RuntimeError("Expected the Mathlib build directory of this checkout on LEAN_PATH.")
    print(f"Mathlib {stage} LEAN_PATH provider .lake/build/lib/lean")


def reports(text):
    entries = re.findall(r"'([^'\n]+)' depends on axioms:\s*\[([^\]]*)\]",
                         text.replace("\n  | ", " "))
    return {key: set(re.split(r",\s*", names)) for key, names in entries}


def main(archive):
    if not __debug__:
        raise RuntimeError("Enable Python assertions for this check.")
    data = archive.read_bytes()
    assert sha256(data).hexdigest() == ARCHIVE_SHA256
    with ZipFile(BytesIO(data)) as z:
        history = z.read("f1219full.log").decode()
        with ZipFile(BytesIO(z.read("source.zip"))) as src:
            bodies = {Path(n).stem: src.read(n).decode() for n in src.namelist()}
    baseline = reports(history)
    assert len(bodies) == 148 and "AClient" not in bodies
    assert len(baseline) == 345 and "EXIT_CODE=0" in history
    assert all(ax <= STANDARD for ax in baseline.values())
    client = Path(__file__).with_name("AClient.lean").read_bytes()
    print("Historical ZIP SHA-256", ARCHIVE_SHA256)
    print("Historical sources", len(bodies), "axiom reports", len(baseline))
    print("AClient.lean SHA-256", sha256(client).hexdigest())
    version = subprocess.check_output(["lean", "--version"], text=True).strip()
    print(version)
    assert "4.33.1" in version
    check_mathlib("before")
    imports = {k: IMPORT.findall(s) for k, s in bodies.items()}
    graph = {k: [dep for dep in deps if dep in bodies] for k, deps in imports.items()}
    order = list(TopologicalSorter(graph).static_order())
    closure = {ROOT}
    for k in reversed(order):
        if k in closure:
            closure.update(graph[k])
    assert len(closure) == 134
    full = set()
    for k in order:
        if "Mathlib" in imports[k] or full.intersection(graph[k]):
            full.add(k)
    bodies["AClient"] = client.decode()
    imports["AClient"] = IMPORT.findall(bodies["AClient"])
    assert imports["AClient"] == [ROOT]
    batches = [
        ("RestrictedReview", [k for k in order if k not in full]),
        ("FullReview", [k for k in order if k in full and k in closure]
         + ["AClient"] + [k for k in order if k in full and k not in closure]),
    ]
    print("Modules in the imported project closure", len(closure))
    print("Each batch shares imports. Module declarations are wrapped in sections.")
    print("AClient.lean is checked inside FullReview with its import removed.")
    print("The standalone client import is not tested by this replay.")
    output = []
    with TemporaryDirectory(prefix="lf-lean-") as tmp:
        env = os.environ.copy()
        paths = [str(Path(s).resolve()) for s in env.get("LEAN_PATH", "").split(os.pathsep) if s]
        env["LEAN_PATH"] = os.pathsep.join([tmp] + paths)
        for batch, keys in batches:
            external = {i for k in keys for i in imports[k] if i not in bodies}
            assert all(i.split(".")[0] in {"Mathlib", "Lean", "Std", "Init"} for i in external)
            if batch == "FullReview":
                external.add("RestrictedReview")
            lines = ["import " + i for i in sorted(external)]
            for k in keys:
                body = IMPORT.sub("", bodies[k])
                assert not re.search(r"(?m)^(?:public )?import\b", body)
                lines.extend(["", "-- " + k, "section", body, "end", ""])
            source = Path(tmp, batch + ".lean")
            content = ("\n".join(lines) + "\n").encode()
            source.write_bytes(content)
            print("Batch", batch, "sections", len(keys), "SHA-256", sha256(content).hexdigest())
            cmd = ["lean", "-j2", "-o", batch + ".olean", source.name]
            print("$", *cmd, flush=True)
            proc = subprocess.run(cmd, cwd=tmp, env=env, stdout=subprocess.PIPE,
                                  stderr=subprocess.STDOUT, text=True, encoding="utf-8")
            print(proc.stdout, end="")
            print(batch, "exit code", proc.returncode, flush=True)
            proc.check_returncode()
            assert "declaration uses 'sorry'" not in proc.stdout
            assert source.with_suffix(".olean").is_file()
            output.append(proc.stdout)
    check_mathlib("after")
    got = reports("\n".join(output))
    assert all(got.get(name) == axioms for name, axioms in baseline.items())
    print("Matched axiom reports 345/345")
    for name in ["IndependentCheck.missingSet", "IndependentCheck.exception"]:
        assert got.get(name) == STANDARD
        print("Checked", name, sorted(got[name]))
    print("PASS grouped replay")


if __name__ == "__main__":
    sys.stdout.reconfigure(encoding="utf-8", newline="\n")
    main(Path(sys.argv[1]))
