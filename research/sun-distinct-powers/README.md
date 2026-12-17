# Asymptotic Sun distinct powers

For every sufficiently large natural number `n`, let `G` be any group
with no element of order `2` through `n + 1`. Every `n`-element subset of
`G` can be ordered as `x₁, …, xₙ` so that `x₁¹, …, xₙⁿ` are pairwise
distinct. The threshold is uniform over groups, including infinite
groups, and the formal statement gives it existentially.

| Lean declaration | Role |
|---|---|
| [`EventualSunDistinctPowers`](Proof/AsymptoticSun.lean#L20) | Exact statement of the asymptotic result |
| [`MuyesserPokrovskiyThm14`](Proof/HallPaige.lean#L45) | Explicit argument formalizing the published subsquare theorem for finite abelian groups, with both exceptions |
| [`SunDistinctPowers.asymptoticSun`](Proof/SunDistinctPowers.lean#L14) | Kernel-checked derivation of the asymptotic result from that argument |

The external mathematical input is Theorem 1.4 of Alp Müyesser and
Alexey Pokrovskiy, [*A random Hall-Paige conjecture*](https://link.springer.com/article/10.1007/s00222-025-01328-x),
*Inventiones Mathematicae* **240** (2025), 779–867. Its Lean statement is
an explicit hypothesis of the final theorem. Lean reports exactly
`propext`, `Classical.choice`, and `Quot.sound` as axioms of that derivation.

## Independent replay

With [Elan](https://github.com/leanprover/elan) and Python 3 installed, run
the following from this directory. Elan selects Lean 4.33.1 using
[`lean-toolchain`](lean-toolchain), and Lake resolves Mathlib and its dependencies
from [`lake-manifest.json`](lake-manifest.json). The Mathlib revision is
`0df444a360eaa60ab8c11dca51a86af692955474`.

```sh
lake exe cache get
lake env python verify.py
```

The verifier checks [`SHA256SUMS`](SHA256SUMS), compiles the 23 archived
modules serially into an empty temporary directory, and checks the axiom
report for the final theorem. Lean performs the proof checking. The
[Windows replay log](logs/Windows-check.txt) records the clean compilation
of these exact sources with the pinned dependencies. Source paths in
that log are relative to this archive.

## Reading guide

1. [AsymptoticSun.lean](Proof/AsymptoticSun.lean) states the target, and
   [HallPaige.lean](Proof/HallPaige.lean) states the external premise.
2. [CharZeroComplete.lean](Proof/CharZeroComplete.lean) assembles the
   characteristic-zero matching, and [ShiftedRational.lean](Proof/ShiftedRational.lean)
   transfers the matching to modular blocks.
3. [CyclicBlockTransfer.lean](Proof/CyclicBlockTransfer.lean) produces
   the eventual finite-order block matching. [FinitePrefix.lean](Proof/FinitePrefix.lean)
   assembles the finite-order prefix.
4. [MainAssembly.lean](Proof/MainAssembly.lean) combines the finite- and
   infinite-order parts, and [SunDistinctPowers.lean](Proof/SunDistinctPowers.lean)
   applies these results to the final theorem.
