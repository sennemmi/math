# Deterministic rainbow matchings in multiplicative intervals (v2.0.0)

Authors: Li Derong (Hohai University, ORCID 0009-0003-6283-1264) and Feng Zixuan (South China Normal University, ORCID 0009-0005-4270-1416) — **equal contribution (co-first authors)**
Release: v2.0.0 (2026-12-19) — supersedes v1.0.0 (https://doi.org/10.5281/zenodo.25412700)

This archive accompanies the separate Zenodo deposit file `main.pdf` (15 pages; SHA-256 `3467aa60679d3fd7167c76cc987ec28575917a620e7a443dd0c5119047101200`, MD5 `0ad5581204853669be8a0ae113040a74`, `1135254` bytes; see `COMPANION_PDF_SHA256.txt`).

## Changes in v2.0.0

- Clarifies the abstract and expands Section 1.1 ("Scope and related work") with explicit comparisons to Muyesser-Pokrovskiy Theorem 1.4, the absolute-width and half-table manuscripts (`51db2ad`, `ea74b14`), the unmodified prime-field sixth/seventh-power note (`eae373c`), Di-Peng (arXiv:2612.26628), Hou-Hu-Wang (arXiv:2612.18393), and the open-math-agents PR #315106 coefficient criterion (including an explicit family missed by both criteria).
- Retains full disclosure that Section 7 invokes Grynkiewicz (2010), Theorem 1.1 (arXiv:0803.2601), and that Section 8 gives an elementary inverse proof when `(p - 1)/2` is prime.

## Reproducing checks and the formatted PDF

From the extracted archive root (Python 3.10+ with assertions enabled, Tectonic 0.17.0):

```sh
python -m pip install -r requirements.txt
python build.py B --check
```

Individual standard-library checks (`B/verify.py`, `B/verify_masks.py`) match `CHECKS.txt`. Verify internal checksums with `sha256sum -c SHA256SUMS.txt`.
