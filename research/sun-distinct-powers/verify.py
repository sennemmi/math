"""Replay the frozen Lean sources in a fresh directory under Lake's environment."""

import hashlib
import os
from pathlib import Path
import subprocess
import tempfile


ROOT = Path(__file__).resolve().parent
FINAL_AXIOMS = (
    "'SunDistinctPowers.asymptoticSun' depends on axioms: "
    "[propext, Classical.choice, Quot.sound]"
)


def main():
    version = subprocess.check_output(["lean", "--version"], cwd=ROOT, text=True)
    print(version.strip(), flush=True)
    if not version.startswith("Lean (version 4.33.1,"):
        raise SystemExit("Expected Lean 4.33.1. Run with lake env python verify.py.")

    sources = []
    for line in (ROOT / "SHA256SUMS").read_text(encoding="ascii").splitlines():
        expected, relative_path = line.split(maxsplit=1)
        source = Path(relative_path)
        actual = hashlib.sha256((ROOT / source).read_bytes()).hexdigest()
        if actual != expected:
            raise SystemExit(f"SHA-256 mismatch: {source.as_posix()}")
        sources.append(source)
    if (
        not sources
        or len(sources) != len(set(sources))
        or set(sources) != {p.relative_to(ROOT) for p in (ROOT / "Proof").glob("*.lean")}
        or sources[-1] != Path("Proof/SunDistinctPowers.lean")
    ):
        raise SystemExit("SHA256SUMS must list every Lean source and end with the final proof.")
    print(f"Verified SHA-256 for {len(sources)} source files.", flush=True)

    with tempfile.TemporaryDirectory(prefix="asymptotic-sun-") as build:
        env = os.environ.copy()
        env["LEAN_PATH"] = os.pathsep.join(
            part for part in (build, env.get("LEAN_PATH")) if part
        )
        for source in sources:
            print(f"Checking {source.stem}", flush=True)
            result = subprocess.run(
                [
                    "lean", "-j1", "-M6500", "--root=Proof", "-o",
                    str(Path(build) / source.with_suffix(".olean").name),
                    source.as_posix(),
                ],
                cwd=ROOT, env=env, text=True, encoding="utf-8",
                stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
            )
            print(result.stdout, end="", flush=True)
            result.check_returncode()
            if source.name == "SunDistinctPowers.lean" and (
                FINAL_AXIOMS not in result.stdout.splitlines()
            ):
                raise SystemExit("Unexpected axiom report for asymptoticSun.")
    print("All Lean modules passed.", flush=True)


if __name__ == "__main__":
    main()
