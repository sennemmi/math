# Deterministic rainbow matchings in multiplicative intervals

Authors: Li Derong (Hohai University) and Feng Zixuan (South China Normal University) — **equal contribution (co-first authors)**
Release: v1.0.0 (2026-12-19)

This archive accompanies the separate Zenodo deposit file `main.pdf` (14 pages; SHA-256 `0af4f79df9ad2e7e067880fe469805ee3b1133c6765927ff112ac83bf5411289`, MD5 `76df523bec5f9e0f378a07ab68010ee1`, `1051949` bytes; see also `COMPANION_PDF_SHA256.txt`).

## Contents

- `build.py`, `requirements.txt`: PDF post-processing build script (adds running heads, footers, page totals, and PDF metadata using `pypdf` and `reportlab`) and pinned dependencies.
- `B/main.tex`, `B/style.tex`: standalone LaTeX source (tested with Tectonic 0.17.0).
- `B/verify.py`, `B/verify_masks.py`: standard-library Python checks verifying the numerical thresholds and small cyclic mask intersections.
- `CHECKS_B.txt`: recorded stdout from running both Python checks.
- `COMPANION_PDF_SHA256.txt`: exact byte size, MD5, and SHA-256 binding this archive to its companion `main.pdf`.
- `SHA256SUMS.txt`: SHA-256 checksums for every file inside this archive (verify with `sha256sum -c SHA256SUMS.txt`).

## Scope note

In Theorem 1.1, the interval W = {s+1, ..., s+k} is consecutive under addition modulo p inside the multiplicative group of nonzero residues mod p, and colours are given by field products x*pi(x). The inverse step in Section 7 invokes Grynkiewicz (2010), Theorem 1.1 (arXiv:0803.2601); Section 8 gives a separate elementary proof when (p-1)/2 is prime. This paper makes no claim of full Lean formalization, polynomial running time, or optimality of the exponent 1/64.

## Reproducing checks and the formatted PDF

Run the standard-library checks from the extracted archive root:

```sh
python B/verify.py
python B/verify_masks.py
```

Rebuild the formatted `B/main.pdf` (with running heads, footers, and metadata; requires Tectonic 0.17.0 and Python 3.10+):

```sh
python -m pip install -r requirements.txt
python build.py B --check
```
