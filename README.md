# math

A long-term collection of machine-checked mathematical proofs, formalizations, and reproducibility artifacts (Lean 4 and Rocq/Coq).

> **Verification & Transparency Policy:** Every proof included here is intended to be checked directly by its proof-assistant kernel (Lean 4 or Rocq/Coq) with zero `sorry` / `Admitted` and no custom axioms. AI-assisted exploration and coding are used in preparing proofs; correctness rests strictly on independent kernel verification, and any prior art discovered during verification is documented explicitly.

## Catalog

| Area | Entry | Verifier | Status / Axioms | Directory / Link |
|---|---|---|---|---|
| **BB(6)** | 3 Shift-Overflow Bouncer Counter non-halting proofs (`#59`, `#73`, `#348` in 515-list) | Lean 4.16.0 (zero Mathlib) | Verified (`propext`, `Classical.choice`, `Quot.sound`) | [`bb6/three-sobc-lean4/`](bb6/three-sobc-lean4/) |
| **BB(6)** | Constructive Rocq/Coq proofs of the same 3 machines | Rocq / Coq 8.18.0 (`coqchk`) | Axiom-free (`Closed under the global context`); **merged** in [busycoq#157](https://github.com/ccz181078/busycoq/pull/157) | [`bb6/three-sobc-rocq/`](bb6/three-sobc-rocq/) |
| **BB(6)** | Independent replay of `#126` (`1RB0RF_1LC1LF_1RD1LC_---1RE_0RC1RF_1RA0LB`) | Lean 4.16.0 (zero Mathlib) | Verified; independent replay only (prior art: [BB6-research#1](https://github.com/hugolikesC/BB6-research/issues/1)) | [`bb6/machine-126-lean4/`](bb6/machine-126-lean4/) |
| **Group theory** | Asymptotic Sun distinct powers theorem (Kourovka 20.100) | Lean 4.33.1 + Mathlib | Verified from explicit Müyesser–Pokrovskiy Theorem 1.4 (`propext`, `Classical.choice`, `Quot.sound`) | [`research/sun-distinct-powers/`](research/sun-distinct-powers/) |
| **Combinatorics** | MO #330620 Gaussian binomial inequality for `(j, k) = (2, 3)` | Lean 4.33.1 + Mathlib | Unconditional, zero external assumptions (`propext`, `Classical.choice`, `Quot.sound`) | [`research/mo-330620-gaussian-binomial/`](research/mo-330620-gaussian-binomial/) |

## Repository Structure

```text
math/
├── bb6/
│   ├── three-sobc-lean4/     # Unified zero-Mathlib Lean 4.16.0 non-halting proofs for 3 BB(6) holdouts
│   ├── three-sobc-rocq/      # Axiom-free constructive Rocq/Coq 8.18.0 proofs (BusyCoq PR #157)
│   └── machine-126-lean4/    # Independent Lean 4.16.0 replay of BB(6) holdout #126 (prior art noted)
└── research/
    ├── sun-distinct-powers/          # Lean 4 proof of the asymptotic Sun distinct powers theorem (Kourovka 20.100)
    └── mo-330620-gaussian-binomial/  # Lean 4 proof of the (j,k)=(2,3) Gaussian binomial inequality (MO #330620)
```

## License

MIT License — see [LICENSE](LICENSE).
