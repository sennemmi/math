# Effective near-full transversals in finite abelian groups

- **Authors (equal contribution / co-first authors):** Li Derong (Hohai University, ORCID [`0009-0003-6283-1264`](https://orcid.org/0009-0003-6283-1264)) and Feng Zixuan (South China Normal University, ORCID [`0009-0005-4270-1416`](https://orcid.org/0009-0005-4270-1416))
- **Zenodo v2.0.0 (2026-12-19, CC BY 4.0):** [`10.5281/zenodo.25414077`](https://doi.org/10.5281/zenodo.25414077) ([record](https://zenodo.org/records/25414077)) — supersedes v1.0.0 ([`10.5281/zenodo.25412451`](https://doi.org/10.5281/zenodo.25412451))
- **Concept DOI (all versions):** [`10.5281/zenodo.25412450`](https://doi.org/10.5281/zenodo.25412450)
- **Preprint:** [`main.pdf`](main.pdf) (22 pages; SHA-256 `84da44a38f684de859a4d445b4d0fb295cfc1ad7417d620bb316ed0bff4691ba`)
- **Code & evidence bundle:** [`artifact/`](artifact/) (exact contents of `li-feng-paper-a-v2-code-and-evidence.zip`, MD5 `122113f5c87fee275151333a53902f09`, 19 files)

## Main Results

Let $A, B$ be arbitrary subsets of size $k = N - t$ in a finite abelian group $G$ of order $N$.

1. **Prescribed colours (Theorem 1.1):** For a prescribed balanced colour set whose complement has small Fourier coefficients, the number of rainbow bijections $f : A \to B$ divided by $(k!)^2 N^{1-k}$ differs from $e^{-1/2}$ by less than $2 \cdot 10^{-6}$ whenever $N \ge 2^{358}$ and $1 \le t \le N^{0.577}$. A second explicit window covers every fixed exponent below $5/8$.
2. **Free colours (Theorem 1.2):** Allowing the output palette to vary, existence holds for $1 \le t \le N^{18/25}$ whenever $N \ge 2^{50000}$, outside the unique two-hole obstruction ($2G = \{0\}$, $t = 2$, and $\sum G - \sum A - \sum B = 0$). For $t \ge \sqrt{N}$, the relative error in the stated energy-dependent count is below $10^{-6}$.

## Verification Scope

- **Python checks (standard library):** `artifact/A/verify_ranges.py`, `artifact/A/verify_arcs.py`, `artifact/A/verify_beyond.py` (stdout archived in `artifact/CHECKS.txt`).
- **Historical Lean 4.33.1 evidence only:** `artifact/A/AClient.lean`, `artifact/A/replay_lean.py`, `artifact/A/lean-replay.txt`, and `artifact/A/lean-archive/F1219_THEOREM2_NEAR_FULL_CLEAN.zip` (148 modules, Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`, standard three axioms `[propext, Classical.choice, Quot.sound]`). This covers **only** the earlier free-palette existence bound ($N \ge 2^{1000}$, $1 \le t \le N^{0.5767659}$), not the new counting bounds or $N^{18/25}$ theorem in `main.pdf`.
- **Integrity:** Verify extracted files with `sha256sum -c artifact/SHA256SUMS.txt` (18/18 entries) and companion PDF binding with `artifact/COMPANION_PDF_SHA256.txt`.
- **Prior art:** Qualitative classification for large subsquares originates in Müyesser–Pokrovskiy (*Invent. Math.* 240, 2025, Theorems 1.1 and 1.4). Related prior distinct-powers release (v2): [`10.5281/zenodo.25402549`](https://doi.org/10.5281/zenodo.25402549).

## Reproducing

See [`artifact/README.md`](artifact/README.md) for the exact Python check, PDF formatting (`build.py` + `requirements.txt` + Tectonic 0.17.0), and grouped Lean 4 replay commands.
