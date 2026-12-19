# Deterministic rainbow matchings in multiplicative intervals

- **Authors (equal contribution / co-first authors):** Li Derong (Hohai University, ORCID [`0009-0003-6283-1264`](https://orcid.org/0009-0003-6283-1264)) and Feng Zixuan (South China Normal University, ORCID [`0009-0005-4270-1416`](https://orcid.org/0009-0005-4270-1416))
- **Zenodo v2.0.0 (2026-12-19, CC BY 4.0):** [`10.5281/zenodo.25414006`](https://doi.org/10.5281/zenodo.25414006) ([record](https://zenodo.org/records/25414006)) — supersedes v1.0.0 ([`10.5281/zenodo.25412700`](https://doi.org/10.5281/zenodo.25412700))
- **Concept DOI (all versions):** [`10.5281/zenodo.25412699`](https://doi.org/10.5281/zenodo.25412699)
- **Preprint:** [`main.pdf`](main.pdf) (15 pages; SHA-256 `3467aa60679d3fd7167c76cc987ec28575917a620e7a443dd0c5119047101200`)
- **Code & evidence bundle:** [`artifact/`](artifact/) (exact contents of `li-feng-paper-b-v2-code-and-evidence.zip`, MD5 `4faec7af5dc86b1830cd3c025dd91386`, 10 files)

## Main Results

Let $W$ be an interval of $k$ consecutive nonzero residues (under addition modulo $p$) inside the multiplicative group of an odd prime $p$, and let $B$ be any $k$-element subset of $\mathbb{F}_p^\times$.

1. **Prime fields (Theorem 1.1):** There is a bijection $\pi : W \to B$ with pairwise distinct products $x\pi(x)$ whenever $k \ge 2^{2048}$ and $h = 1 - k/(p-1) \ge k^{-1/64}$, tolerating up to $3h^2 k / 2^{36}$ distinct row replacements and requiring no sum condition on $B$.
2. **Sparse tables (Corollary 4.3):** For $k/(p-1) \le 0.42$ and up to $3k/1024$ row replacements, $k \ge 2^{64}$ suffices.
3. **Finite abelian groups & elementary inverse step (Theorem 1.2, Section 8):** Generalization to finite abelian groups under explicit cyclic Sylow and character-sum hypotheses at small index, without graph regularity or removal lemmas. Section 7 invokes Grynkiewicz (2010), Theorem 1.1 (`arXiv:0803.2601`); Section 8 gives an elementary inverse proof when $(p-1)/2$ is prime.

## Verification Scope

- **Python checks (standard library):** `artifact/B/verify.py` and `artifact/B/verify_masks.py` (stdout archived in `artifact/CHECKS.txt`).
- **Integrity:** Verify extracted files with `sha256sum -c artifact/SHA256SUMS.txt` (9/9 entries) and companion PDF binding with `artifact/COMPANION_PDF_SHA256.txt`.
- **Boundary:** No claim of full Lean formalization, polynomial running time, or optimality of the exponent $1/64$.

## Reproducing

See [`artifact/README.md`](artifact/README.md) for the exact Python check and PDF formatting (`build.py` + `requirements.txt` + Tectonic 0.17.0) commands.
