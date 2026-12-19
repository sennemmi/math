# Effective near-full transversals in finite abelian groups

Authors: Li Derong (Hohai University) and Feng Zixuan (South China Normal University) — **equal contribution (co-first authors)**
Release: v1.0.0 (2026-12-19)

This archive accompanies the separate Zenodo deposit file `main.pdf` (21 pages; SHA-256 `c6e57b34691c8d8139bc4d7aa1dd1108c2f83d0c9cf3ff40d760e297809cfbfd`, MD5 `2406ee96457be767b2a8c4222b09355f`, `1554533` bytes; see also `COMPANION_PDF_SHA256.txt`).

## Contents

- `build.py`, `requirements.txt`: PDF post-processing build script (adds running heads, footers, page totals, and PDF metadata using `pypdf` and `reportlab`) and pinned dependencies.
- `A/main.tex`, `A/style.tex`, `A/estimates.tex`, `A/diagrams.tex`, `A/ranges.tex`, `A/free.tex`: standalone LaTeX source (tested with Tectonic 0.17.0).
- `A/verify_ranges.py`, `A/verify_arcs.py`, `A/verify_beyond.py`: standard-library Python checks for the numerical inequalities and small-graph counts referenced in the proofs.
- `CHECKS_A.txt`: recorded stdout from running the three Python checks.
- `A/AClient.lean`: client file restating the two historical free-palette existence theorems at N >= 2^1000 and 1 <= t <= N^(5767659/10000000).
- `A/replay_lean.py`: grouped client replay driver verifying the archive hash, Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`, and axiom lists.
- `A/lean-replay.txt`: recorded replay transcript (Lean 4.33.1, 345 historical axiom reports + 2 client axiom reports, all using only `propext`, `Classical.choice`, `Quot.sound`).
- `A/lean-archive/F1219_THEOREM2_NEAR_FULL_CLEAN.zip`: archived 148-module Lean 4 build bundle (SHA-256 `35474a8a12926e4fa1ae029e0bc0c148c4dcaba39b37dd7550a7ba67ad496c79`) predating `AClient.lean`.
- `COMPANION_PDF_SHA256.txt`: exact byte size, MD5, and SHA-256 binding this archive to its companion `main.pdf`.
- `SHA256SUMS.txt`: SHA-256 checksums for every file inside this archive (verify with `sha256sum -c SHA256SUMS.txt`).

## Scope note

The Lean 4.33.1 evidence covers only the historical free-palette existence theorem at N >= 2^1000 and 1 <= t <= N^0.5767659. It does not formalize the new counting bounds or the N^(18/25) theorems proved in `main.pdf`. The grouped replay removes `AClient.lean`'s import line and checks the two declarations inside the shared `FullReview` environment; it does not compile `AClient.lean` as a standalone file.

## Reproducing checks and the formatted PDF

Run the standard-library checks from the extracted archive root:

```sh
python A/verify_ranges.py
python A/verify_arcs.py
python A/verify_beyond.py
```

Rebuild the formatted `A/main.pdf` (with running heads, footers, and metadata; requires Tectonic 0.17.0 and Python 3.10+):

```sh
python -m pip install -r requirements.txt
python build.py A --check
```

## Reproducing the grouped Lean check

Run from inside a clean, built Mathlib checkout at commit `0df444a360eaa60ab8c11dca51a86af692955474` (Lean 4.33.1). Pass **absolute paths** to the extracted archive and redirect stdout **outside** the Mathlib checkout so the clean-worktree check (`git status --porcelain=v1 --untracked-files=all`) passes:

```sh
PKG=/absolute/path/to/extracted-paper-a-archive
cd /absolute/path/to/mathlib4-0df444a36
lake env python -X utf8 "$PKG/A/replay_lean.py" "$PKG/A/lean-archive/F1219_THEOREM2_NEAR_FULL_CLEAN.zip" > "$PKG/replay.txt"
```

## Related prior releases

- Prior distinct-powers release (v2): https://doi.org/10.5281/zenodo.25402549
