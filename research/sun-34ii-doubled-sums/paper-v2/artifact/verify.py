"""Replay the finite proofs, record checks and published certificate sizes."""
from pathlib import Path
from hashlib import sha256
import sys
import subprocess

ROOT = Path(__file__).resolve().parent
if not __debug__:
    raise SystemExit("Run without -O or PYTHONOPTIMIZE")

if "--integrity" in sys.argv:
    manifest = (ROOT / "SHA256SUMS.txt").read_text(encoding="utf8").splitlines()
    for line in manifest:
        expected, name = line.split("  ", 1)
        if sha256((ROOT / name).read_bytes()).hexdigest() != expected:
            raise ValueError(f"SHA-256 mismatch: {name}")
    print("SHA-256 entries verified:", len(manifest), flush=True)

for name in ("receipt", "check_certificate", "check_pure", "c6_local_certificate",
             "c8_local", "bounds"):
    print(f"--- {name} ---", flush=True)
    subprocess.run([sys.executable, "-B", "-X", "utf8", name + ".py"],
                   cwd=ROOT / "evidence", check=True)
print("All finite checks passed. No Lean compilation was performed.")
