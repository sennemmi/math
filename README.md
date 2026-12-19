# math

A long-term collection of machine-checked mathematical proofs, formalizations, and reproducibility artifacts (Lean 4 and Rocq/Coq).

> **Verification & Transparency Policy:** Every proof included here is intended to be checked directly by its proof-assistant kernel (Lean 4 or Rocq/Coq) with zero `sorry` / `Admitted` and no custom axioms. AI-assisted exploration and coding are used in preparing proofs; correctness rests strictly on independent kernel verification, and any prior art discovered during verification is documented explicitly.

## Catalog

| Area | Entry | Verifier | Status / Axioms | Directory / Link |
|---|---|---|---|---|
| **BB(6)** | 3 Shift-Overflow Bouncer Counter non-halting proofs (`#59`, `#73`, `#348` in 515-list) | Lean 4.16.0 (zero Mathlib) | Verified (`propext`, `Classical.choice`, `Quot.sound`) | [`bb6/three-sobc-lean4/`](bb6/three-sobc-lean4/) |
| **BB(6)** | Constructive Rocq/Coq proofs of the same 3 machines | Rocq / Coq 8.18.0 (`coqchk`) | Axiom-free (`Closed under the global context`); **merged** in [busycoq#157](https://github.com/ccz181078/busycoq/pull/157) | [`bb6/three-sobc-rocq/`](bb6/three-sobc-rocq/) |
| **BB(6)** | Independent replay of `#126` (`1RB0RF_1LC1LF_1RD1LC_---1RE_0RC1RF_1RA0LB`) | Lean 4.16.0 (zero Mathlib) | Verified; independent replay only (prior art: [BB6-research#1](https://github.com/hugolikesC/BB6-research/issues/1)) | [`bb6/machine-126-lean4/`](bb6/machine-126-lean4/) |
| **Group theory** | Sun distinct powers (Kourovka 20.100) — **v2**: unconditional arbitrary-group `n=8` (`628/628`), all-prime two-hole (`90/90`), `d>64k` linear envelope (`27/27`), v1 conditional chain (`23/23`), plus effective `v2` preprint ($n \ge 2^{358}$, $n \le 11$, $C_{2\ell}$) | Lean 4.33.1 + Mathlib & audited replays | Verified (`propext`, `Classical.choice`, `Quot.sound`); Zenodo v2 [`10.5281/zenodo.25402549`](https://doi.org/10.5281/zenodo.25402549) (all versions: [`10.5281/zenodo.25367116`](https://doi.org/10.5281/zenodo.25367116)) | [`research/sun-distinct-powers/`](research/sun-distinct-powers/) |
| **Additive combinatorics** | Sun §3.4(ii) bidirectional doubled-sum matchings ($a+2b \lor 2a+b$) — **v2**: unrestricted $n \le 6$ ($n=4,5$ Lean 4, $n=6$ integer certificates), common $C_6/C_8$ arbitrary $n$, collision-preserving height criterion, $E \oplus Q$ ($n \le 9$), bounded doubled-image support reduction, 7-point bound $\le 136{,}276$ | Lean 4.33.1 (`100/100` v1, `111/111` v2 archived) & exact integer replays | Verified (`propext`, `Classical.choice`, `Quot.sound`); Zenodo v2 [`10.5281/zenodo.25417375`](https://doi.org/10.5281/zenodo.25417375) (all versions: [`10.5281/zenodo.25407484`](https://doi.org/10.5281/zenodo.25407484)) | [`research/sun-34ii-doubled-sums/`](research/sun-34ii-doubled-sums/) |
| **Additive combinatorics** | Effective near-full transversals in finite abelian groups (Li & Feng, co-first): prescribed-colour counts ($N \ge 2^{358}$, $t \le N^{0.577}$), free-colour existence & two-sided relative counting ($N \ge 2^{50000}$, $t \le N^{18/25}$), plus archived historical Lean 4.33.1 evidence ($N \ge 2^{1000}$, $t \le N^{0.5767659}$) | Preprint (22 pp.), Python checks & archived Lean 4.33.1 (`148` modules) | Zenodo v2 [`10.5281/zenodo.25414077`](https://doi.org/10.5281/zenodo.25414077) (all versions: [`10.5281/zenodo.25412450`](https://doi.org/10.5281/zenodo.25412450)) | [`research/li-feng-near-full-transversals/`](research/li-feng-near-full-transversals/) |
| **Additive combinatorics** | Deterministic rainbow matchings in multiplicative intervals (Li & Feng, co-first): prime fields ($k \ge 2^{2048}$, $h \ge k^{-1/64}$, row replacements), sparse tables ($k \ge 2^{64}$), finite abelian generalization (regularity-free; invokes Grynkiewicz 2010 Thm 1.1) | Preprint (15 pp.) & Python checks | Zenodo v2 [`10.5281/zenodo.25414006`](https://doi.org/10.5281/zenodo.25414006) (all versions: [`10.5281/zenodo.25412699`](https://doi.org/10.5281/zenodo.25412699)) | [`research/li-feng-multiplicative-intervals/`](research/li-feng-multiplicative-intervals/) |
| **Combinatorics** | MO #330620 Gaussian binomial inequality for `(j, k) = (2, 3)` | Lean 4.33.1 + Mathlib | Unconditional, zero external assumptions (`propext`, `Classical.choice`, `Quot.sound`) | [`research/mo-330620-gaussian-binomial/`](research/mo-330620-gaussian-binomial/) |

## Repository Structure

```text
math/
├── bb6/
│   ├── three-sobc-lean4/     # Unified zero-Mathlib Lean 4.16.0 non-halting proofs for 3 BB(6) holdouts
│   ├── three-sobc-rocq/      # Axiom-free constructive Rocq/Coq 8.18.0 proofs (BusyCoq PR #157)
│   └── machine-126-lean4/    # Independent Lean 4.16.0 replay of BB(6) holdout #126 (prior art noted)
└── research/
    ├── sun-distinct-powers/          # Sun distinct powers v2 preprint + Lean 4 proofs (Kourovka 20.100)
    ├── sun-34ii-doubled-sums/              # Sun §3.4(ii) v2 preprint (Zenodo 10.5281/zenodo.25417375) + Lean 4 proofs & integer certificates
    ├── li-feng-near-full-transversals/     # Paper A v2: effective near-full transversals (Zenodo 10.5281/zenodo.25414077)
    ├── li-feng-multiplicative-intervals/   # Paper B v2: deterministic rainbow matchings (Zenodo 10.5281/zenodo.25414006)
    └── mo-330620-gaussian-binomial/        # Lean 4 proof of the (j,k)=(2,3) Gaussian binomial inequality (MO #330620)
```

## License

MIT License — see [LICENSE](LICENSE).
