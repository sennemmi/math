# Bidirectional doubled-sum matchings for Sun's conjecture

**[Derong Li](https://orcid.org/0009-0003-6283-1264)** (Hohai University) and **[Zixuan Feng](https://orcid.org/0009-0005-4270-1416)** (South China Normal University)

This directory contains a revised English manuscript, its typesetting source and the finite evidence used in the proofs. The earlier public files remain available in the [first version](https://doi.org/10.5281/zenodo.25407485). The new draft has no separate DOI.

## Read and replay

Use Python 3.10 or later with the standard library. The release was tested with Python 3.12. Run the following from the directory containing `main.pdf`, after extracting all the files. Run the integrity check before any local rebuild.

```sh
python -B verify.py --integrity
```

The command checks SHA-256 digests including the PDF, reads the archived Lean sources and transcripts, and runs the integer and local enumeration checks. Run without optimization. Each checker fails on a rejected assertion or inconsistent result. The expected transcript is in `CHECKS.txt`. The source checkout checks the full historical log in the parent directory. The standalone archive uses the filtered log included at the top level, so the status text for that line differs. The manifest covers the files in the corresponding distribution.

| Evidence | What it establishes |
| --- | --- |
| `evidence/check_certificate.py` | 773 records for size four with explicit integer linear combinations |
| `evidence/check_pure.py` | Four negative controls, then the 11,332-record five-point trace and the 106,206-record six-point trace |
| `evidence/c6_local_certificate.py` and `evidence/c8_local.py` | All proper local shapes and histograms used by the two cyclic proofs, plus the small allocation tests |
| `evidence/bounds.py` | Squared areas and order bounds on the actual seven-point difference subgroup and the seven- and eight-label partitions |
| `evidence/receipt.py` | Source hashes and axiom-list consistency in four archived runs, including the unrestricted five-point result |

The unrestricted seven-point case remains unresolved. The paper excludes groups of exponent dividing four at seven points and bounds a hypothetical failure's difference subgroup by 136,276. The proof for nine points requires the stated split-group hypothesis. The local tables require the global allocation arguments in the paper.

## Typesetting

Install Tectonic and put it on the executable search path. Its first run may download standard TeX packages. Use a working copy if you want to retain the original checksummed PDF.

```sh
python -B build.py
```

The script copies the TeX into an isolated temporary directory, runs Tectonic in untrusted mode and replaces the local `main.pdf` on success. Other TeX installations or fonts may give different PDF bytes. The article uses no external bibliography tool, image files or PDF postprocessing.

## Formal evidence

The first archive contains 100 Lean source files, a historical hash list and 87 reported axiom lists. In the source checkout these files are in the parent directory. Four historical files used special line endings. The verifier checks the LF hashes first, then reconstructs the older byte sequences in memory. The standalone archive includes only relevant transcript records. The supplemental archive in `evidence/supplement` contains six modules and 17 lists. The first two archives share Basic.lean. The third run used 82 modules, including 25 from the first archive and two more from the second. Its 55 additional sources, 82 hashes and 116 axiom lists are in `evidence/combined`. Its checker resolves shared sources by digest.

A fourth archive, in [evidence/five](evidence/five/README.md), contains all 111 project modules for the unrestricted five-point theorem and 102 axiom reports. The final labelled and finite-set statements appear in [CGenFiveComplete.lean](evidence/five/lean/CGenFiveComplete.lean). The four runs used Lean 4.33.1 with Mathlib already installed. They overlap in their local dependencies. The archived records do not identify the exact historical Mathlib commit.

The scripts perform no Lean build. Appendix B lists the covered statements and the arguments assumed from other theorems. The Python integer replay covers five and six points independently of Lean. For six points it verifies all branches after the written reduction using the five-point theorem. The archive includes no complete six-point Lean instance. The 46 local-table theorems cover the direction from accepted histograms to witnesses. The global cyclic induction, height switching, exponent-four result and seven-point order calculation remain written proofs.

## Source map

The LaTeX entry point is `main.tex`. Sections under `sections/` are read in the order shown there. The finite proofs require no generator, private service or network request. The verification script only reads local files. The proof data, finite algorithms and supporting source files should accompany the article in any review copy.
