# Effective Rainbow Transversals for Sun's Distinct-Powers Conjecture (v2)

This archive accompanies the **v2** preprint (*Effective rainbow transversals for Sun's distinct-powers conjecture*, Derong Li, Hohai University, December 19, 2026; Zenodo Concept DOI [`10.5281/zenodo.25367116`](https://doi.org/10.5281/zenodo.25367116)) and preserves the **v1** conditional asymptotic Lean 4.33.1 formalization intact.

## Summary of Results and Verification Boundaries

We strictly distinguish three levels of verification: **Lean 4.33.1 kernel-checked proofs** (zero `sorry`, zero `native_decide`, only `[propext, Classical.choice, Quot.sound]`), **exhaustive finite positive certificates**, and **self-contained written mathematical proofs**. The full Kourovka Notebook Problem 20.100 at intermediate set sizes $12 \le n < 2^{358}$ remains open.

| Component | Statement | Verification Level | Location |
|---|---|---|---|
| **v2 Preprint & Supplement** | Arbitrary groups $1 \le n \le 11$ or $n \ge 2^{358}$ (and all $n \ge 1$ for infinite-order elements); effective finite-abelian near-full transversals ($N \ge 2^{358}, \delta = 0.0767659$ and $N \ge 2^{6{,}000{,}000}, \delta = 6/59 + 1/500000$); complete $C_{2\ell}$ classification; unconditional all-prime three-hole ($p \ge 5$); linear $d > (3+\epsilon)k$ and composite $n \ge 42{,}901$ scheduling | Audited written proof + independent Python/C++ replays (`paper-v2/SHA256SUMS.txt`) | [`paper-v2/main_v2.pdf`](paper-v2/main_v2.pdf), [`paper-v2/supplement.pdf`](paper-v2/supplement.pdf) |
| **Arbitrary groups, $n = 8$** | `SunDistinctPowers.distinct_powers_eight_arbitrary`: unconditional distinct-powers ordering in any group without elements of order $2,\dots,9$ | **Lean 4.33.1 kernel-checked** (`628/628` clean rebuild, `[propext, Classical.choice, Quot.sound]`) | [`extensions/n8-arbitrary/`](extensions/n8-arbitrary/) ([receipt](extensions/n8-arbitrary/COMPLETE_N8_VERIFICATION.md)) |
| **All-prime interval two-hole ($p \ge 7$)** | `DensePrime.twoHole_all_primes` & `DensePrime.twoHole_allowed_ratio` | **Lean 4.33.1 kernel-checked** (`90/90` clean rebuild, 273 axiom reports, standard 3 axioms) | [`extensions/dense-prime/`](extensions/dense-prime/) ([receipt](extensions/dense-prime/LEAN_DENSE_VERIFICATION.md)) |
| **Linear modulus envelope ($k \ge 16{,}000, d > 64k$)** | `DensePrime.LinearEnvelope.rainbow` (arbitrary offset, prime or composite modulus, zero external assumptions) | **Lean 4.33.1 kernel-checked** (`27/27` clean rebuild, 58 axiom reports, standard 3 axioms) | [`extensions/dense-prime/`](extensions/dense-prime/) ([receipt](extensions/dense-prime/LEAN_DENSE_VERIFICATION.md)) |
| **Local algebraic & combinatorial engines** | Signed lift ($d > 2(k-1)^{2k}$), quadratic envelope ($k \ge 4096, d > (k-1)^2$), $\mathbb{F}_2^d$ ($t \in \{1,2,3\}$), two-partition totally unimodular fiber bound, abelian characters & sparse Parseval | **Lean 4.33.1 kernel-checked** (standard 3 axioms; see per-module receipts) | [`extensions/dense-prime/`](extensions/dense-prime/) |
| **v1 Conditional Asymptotic Chain (Frozen)** | `SunDistinctPowers.asymptoticSun`: non-effective asymptotic theorem in arbitrary groups from explicit premise `MuyesserPokrovskiyThm14` | **Lean 4.33.1 kernel-checked** (`23/23` frozen modules, standard 3 axioms) | [`Proof/`](Proof/), [`verify.py`](verify.py) |

## Directory Structure

```text
sun-distinct-powers/
├── Proof/                              # v1 frozen 23-module conditional asymptotic Lean 4 chain
├── logs/                               # v1 clean Windows replay log
├── verify.py, SHA256SUMS, lakefile.toml, lake-manifest.json, lean-toolchain
├── paper-v2/                           # v2 34-page preprint + 5-page supplement + TeX + audited evidence bundle
│   ├── main_v2.pdf, supplement.pdf
│   ├── main_v2.tex, frontmatter.tex, fourier.tex, thin.tex, finite.tex, ...
│   ├── compile_v2.ps1, verify_v2.ps1, SHA256SUMS.txt, REPRODUCIBILITY.md, V1_CORRECTIONS.md
│   └── evidence/                       # Independent audit scripts, finite positive replays, and raw Lean receipts
└── extensions/
    ├── scaled-prime-power-eight/       # Prime-power n=8 scaled Schur-valuation Lean 4 modules
    ├── n8-arbitrary/                   # Unconditional arbitrary-group n=8 Lean 4 proof (628/628 modules)
    └── dense-prime/                    # Lean 4 modules for two-hole (90/90), d>64k (27/27), F_2^d, TU fibers, etc.
```

## Independent Replay

### 1. v1 Frozen 23-Module Lean 4 Chain
With [Elan](https://github.com/leanprover/elan) and Python 3 installed (Lean 4.33.1, Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`):

```sh
lake exe cache get
lake env python verify.py
```

### 2. v2 Preprint, Audit Scripts, and Clean Lean Receipts
- Verify all 106 files in `paper-v2/` (PowerShell): `.\paper-v2\verify_v2.ps1`
- Recompile `main_v2.pdf` and `supplement.pdf` (Tectonic 0.17.0): `.\paper-v2\compile_v2.ps1`
- See [`paper-v2/REPRODUCIBILITY.md`](paper-v2/REPRODUCIBILITY.md) for the independent Python/C++ audit replays (`audit_all_v2.py`, `audit_binary_holes_v2.py`, `audit_boss_v2.py`, `replay_cpp.sh`) and clean Lean receipt verification (`d1219_check_clean_receipt.py`).
