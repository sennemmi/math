# Bidirectional Doubled-Sum Matchings for Sun's Conjecture (§3.4(ii))

This archive accompanies the preprint *Bidirectional doubled-sum matchings for Sun's conjecture* (Zenodo DOI [`10.5281/zenodo.25407485`](https://doi.org/10.5281/zenodo.25407485), Concept DOI [`10.5281/zenodo.25407484`](https://doi.org/10.5281/zenodo.25407484), December 19, 2026), studying Conjecture 3.4(ii) of Zhi-Wei Sun (arXiv:1309.1679v9): given equally sized finite subsets $A, B$ of an additive abelian group $G$, does there exist a bijection with pairwise distinct sums in at least one orientation, $a + 2b$ or $2a + b$? (Here $2B = \{2b : b \in B\}$, not $B + B$.)

## Summary of Results and Verification Boundaries

The unrestricted conjecture at general $n \ge 6$ remains open. We strictly distinguish Lean 4.33.1 kernel-checked proofs (`100/100` cold-rebuilt modules, `87/87` axiom receipts, only `[propext, Classical.choice, Quot.sound]`, zero `sorry` / `native_decide`), explicit-argument Lean theorems (published results passed as parameters, not axioms), and exact finite/written arguments:

| Component | Verification Level | Location |
|---|---|---|
| Arbitrary abelian groups, $n = 4$ (`Sun34.four`) | **Lean 4.33.1 unconditional** | [`lean/SizeFour.lean`](lean/SizeFour.lean) |
| Torsion killed by 2 (both orientations simultaneously), $|2A|, |2B| \le 2$, common subgroup $|H| \le 5$ or $H \hookrightarrow (\mathbb{Z}/2)^3$ (geometric `CubeStructural` + certificate `CubeMain`) | **Lean 4.33.1 unconditional** | [`lean/`](lean/) ([`LEAN_VERIFICATION.md`](LEAN_VERIFICATION.md)) |
| General engines: `IntegerDAG.Cert.sound`, `DifferentialLoad.forward` ($8(R+C) \le n(n-1)$), `Rectangle.extendEither`, `Ferrers.galeRyser` | **Lean 4.33.1 unconditional** | [`lean/`](lean/) |
| 2-primary torsion $\le C_2$ & elementary 2-group dominance order; common prime-order subgroup reduction | **Lean 4.33.1 with explicit published-theorem parameter** (Arsovski 2011 Snevily; Alon multiset theorem; not added axioms) | [`lean/GaleSnevily.lean`](lean/GaleSnevily.lean), [`lean/AlonPrime.lean`](lean/AlonPrime.lean) |
| Arbitrary abelian groups, $n = 5$ (41,074-node integer DAG certificate) | Exact integer replay (`verify_v1.py --replay`), **not Lean-formalized** | [`paper-v1/evidence/`](paper-v1/evidence/) |
| Large-$n$ high-energy / near-fourfold-closure obstruction (citing KKKO 2018 Thm 5.1(ii)) & fixed-$H$ finite reductions ($C_6: n \le 810$, $C_8: n \le 4536$; bounded searches not completed) | Audited written proofs | [`paper-v1/main.pdf`](paper-v1/main.pdf) |

## Directory Structure

```text
sun-34ii-doubled-sums/
├── lean/                   # 100 Lean 4.33.1 source modules (LF-normalized)
├── LEAN_SHA256SUMS.txt     # Source hash manifest
├── LEAN_VERIFICATION.md    # Sanitized verification summary (100/100, 87/87 axioms)
├── clean_cloud.log         # Sanitized receipt transcript
└── paper-v1/               # 13-page preprint PDF, LaTeX sources, audit notes, replay code & data
    ├── main.pdf, main.tex, sections/
    ├── AUDIT_NOTES.md, REPRODUCIBILITY.md, RELEASE_FILE_LIST.md, ZENODO_V1_RELEASE_NOTES.md
    ├── verify_v1.py, make_release_zip.py, compile.sh, compile.ps1, SHA256SUMS.txt
    └── evidence/           # Replay logs, scripts, and compressed n=5 integer proof
```

## Independent Verification

From `paper-v1/` (Python 3 standard library):

```sh
python verify_v1.py --public-receipt
```

To also re-run the exact finite replays (including the unrestricted $n=5$ integer DAG certificate):

```sh
python verify_v1.py --public-receipt --replay
```

To recompile `main.pdf`, see [`paper-v1/REPRODUCIBILITY.md`](paper-v1/REPRODUCIBILITY.md).
