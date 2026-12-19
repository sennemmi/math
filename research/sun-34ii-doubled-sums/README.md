# Bidirectional Doubled-Sum Matchings for Sun's Conjecture (§3.4(ii))

- **Authors:** Derong Li (Hohai University, ORCID [`0009-0003-6283-1264`](https://orcid.org/0009-0003-6283-1264)) and Zixuan Feng (South China Normal University, ORCID [`0009-0005-4270-1416`](https://orcid.org/0009-0005-4270-1416))
- **Latest Release — Zenodo v2.0.0 (2026-12-19, CC BY 4.0):** [`10.5281/zenodo.25417375`](https://doi.org/10.5281/zenodo.25417375) ([record](https://zenodo.org/records/25417375)) — supersedes v1.0.0 ([`10.5281/zenodo.25407485`](https://doi.org/10.5281/zenodo.25407485))
- **Concept DOI (all versions):** [`10.5281/zenodo.25407484`](https://doi.org/10.5281/zenodo.25407484)
- **v2 Preprint:** [`paper-v2/main.pdf`](paper-v2/main.pdf) (30 pages; SHA-256 `1fd98189ad558b7578f6d0aa500ee3e2898836fd80cec298e46dfecb573d0b83`)
- **v2 Code & Evidence:** [`paper-v2/artifact/`](paper-v2/artifact/) (exact contents of `Sun-C-revision-with-evidence.zip`, MD5 `91b114b9f686bf38feec567c0000b2cd`, 322 entries)

This project studies Conjecture 3.4(ii) of Zhi-Wei Sun (arXiv:1309.1679v9): given equally sized finite subsets $A, B$ of an additive abelian group $G$, does there exist a bijection with pairwise distinct sums in at least one orientation, $a + 2b$ or $2a + b$? (Here $2B = \{2b : b \in B\}$, not $B + B$.)

## v2.0.0 Main Results & Verification Boundaries

Unrestricted $n = 7$ and the general conjecture remain open. The one-sided linear doubler-defect tolerance theorem is reserved for a separate paper.

| Component | Verification Level | Location |
|---|---|---|
| Unrestricted arbitrary abelian groups, $n = 4$ and $n = 5$ (labelled and set-level) | **Archived Lean 4.33.1** (`111/111` module logs verified, standard axioms `[propext, Classical.choice, Quot.sound]`; Lean not recompiled in v2 round, cloud Mathlib commit hash pending pinning) | [`paper-v2/artifact/`](paper-v2/artifact/) |
| Unrestricted arbitrary abelian groups, $n = 6$ | Written reduction + independently replayed integer certificate (**not Lean**) | [`paper-v2/main.pdf`](paper-v2/main.pdf), [`paper-v2/artifact/`](paper-v2/artifact/) |
| Common cyclic subgroups $C_6$ and $C_8$ (arbitrary $n$) | Written proof + replayed finite local tables | [`paper-v2/main.pdf`](paper-v2/main.pdf), [`paper-v2/artifact/`](paper-v2/artifact/) |
| Collision-preserving real-height switching criterion; $E \oplus Q$ ($2E = 0$, $Q[2] = 0$) through $n \le 9$ | Written proof | [`paper-v2/main.pdf`](paper-v2/main.pdf) |
| Bounded doubled-image support $(|2A|, |2B|)$ finite reduction; 7-point failure bound $\le 136{,}276$ (ruled out when exponent divides 4) | Written proof + local checks | [`paper-v2/main.pdf`](paper-v2/main.pdf) |
| v1 archive (`100/100` cold-rebuilt Lean 4.33.1, `87/87` axiom receipts, `n=4` Lean + `n=5` DAG) | Preserved intact for v1.0.0 reproducibility | [`lean/`](lean/), [`paper-v1/`](paper-v1/), [`LEAN_VERIFICATION.md`](LEAN_VERIFICATION.md) |

## Directory Structure

```text
sun-34ii-doubled-sums/
├── paper-v2/               # v2.0.0 (30-page PDF, LaTeX, replay scripts, 111/111 archived Lean logs)
│   ├── main.pdf
│   └── artifact/           # Exact extraction of Sun-C-revision-with-evidence.zip (322 files)
├── paper-v1/               # Historical v1.0.0 (13-page PDF, LaTeX, replay code & evidence)
├── lean/                   # Historical v1.0.0 Lean 4.33.1 sources (100/100 modules)
├── LEAN_SHA256SUMS.txt     # v1 source hash manifest
├── LEAN_VERIFICATION.md    # v1 verification summary
└── clean_cloud.log         # v1 receipt transcript
```
