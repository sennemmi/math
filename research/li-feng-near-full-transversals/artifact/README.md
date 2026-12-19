# Effective near-full transversals in finite abelian groups (v2.0.0)

Authors: Li Derong (Hohai University, ORCID 0009-0003-6283-1264) and Feng Zixuan (South China Normal University, ORCID 0009-0005-4270-1416) — **equal contribution (co-first authors)**
Release: v2.0.0 (2026-12-19) — supersedes v1.0.0 (https://doi.org/10.5281/zenodo.25412451)

This archive accompanies the separate Zenodo deposit file `main.pdf` (22 pages; SHA-256 `84da44a38f684de859a4d445b4d0fb295cfc1ad7417d620bb316ed0bff4691ba`, MD5 `1ff093ea96c5193114f2cf35d4fa439a`, `1611070` bytes; see `COMPANION_PDF_SHA256.txt`).

## Changes in v2.0.0

- Clarifies the abstract and Theorem 1.2 statement with the two-sided relative error bound `< 10^-6` for `sqrt(N) <= t <= N^(18/25)`.
- Expands Section 1.1 with explicit comparisons to Tang-Zhao (arXiv:2609.11006v2) and the unpublished linear-existence/counting manuscript (revision `ea74b14`), noting exact overlap on the two-position coefficient and the `N^(3/4)` range.
- Updates reference [3] (Eberhard-Manners-Mrazovic) to the published *Advances in Mathematics* 404 (2022), 108423 DOI, and tightens Section 7 formal-scope phrasing.

## Reproducing checks and the formatted PDF

From the extracted archive root (Python 3.10+ with assertions enabled, Tectonic 0.17.0):

```sh
python -m pip install -r requirements.txt
python build.py A --check
```

Individual standard-library checks (`A/verify_ranges.py`, `A/verify_arcs.py`, `A/verify_beyond.py`) match `CHECKS.txt`. Verify internal checksums with `sha256sum -c SHA256SUMS.txt`.

## Reproducing the grouped Lean 4.33.1 check

The Lean material documents **only** the earlier free-palette existence theorem at `N >= 2^1000`, `1 <= t <= N^(5767659/10000000)`. Run from inside a clean, built Mathlib checkout at commit `0df444a360eaa60ab8c11dca51a86af692955474`, passing absolute paths and redirecting output **outside** the checkout:

```sh
PKG=/absolute/path/to/extracted-paper-a-v2-archive
cd /absolute/path/to/mathlib4-0df444a36
lake env python -X utf8 "$PKG/A/replay_lean.py" "$PKG/A/lean-archive/F1219_THEOREM2_NEAR_FULL_CLEAN.zip" > "$PKG/replay.txt"
```
