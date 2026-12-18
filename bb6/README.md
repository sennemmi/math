# BB(6) Formal Non-Halting Proofs

This directory collects formal non-halting proofs for 6-state, 2-symbol Busy Beaver (`BB(6)`) holdout Turing machines from the [BBChallenge 515-list snapshot](https://wiki.bbchallenge.org/w/images/0/07/BB6_holdouts_515.txt).

## Summary of Machines

| 515-list Row | Standard TM Description | Lean 4 Proof | Rocq / Coq Proof | Notes |
|---:|---|---|---|---|
| 59 | `1RB---_0RC0LA_1LD0RB_1LE0RF_1LF1LC_1LB0LD` | [`three-sobc-lean4/`](three-sobc-lean4/) (`BB.Spec.bb6_59`) | [`three-sobc-rocq/M_1RBHHH_0RC0LA_1LD0RB_1LE0RF_1LF1LC_1LB0LD.v`](three-sobc-rocq/M_1RBHHH_0RC0LA_1LD0RB_1LE0RF_1LF1LC_1LB0LD.v) | Shift-overflow bouncer counter; **merged** in [busycoq#157](https://github.com/ccz181078/busycoq/pull/157) |
| 73 | `1RB0LE_1RC0LD_1RD1RA_1RE0RB_0LA0RF_1LE---` | [`three-sobc-lean4/`](three-sobc-lean4/) (`BB.Spec.bb6_73`) | [`three-sobc-rocq/M_1RB0LE_1RC0LD_1RD1RA_1RE0RB_0LA0RF_1LEHHH.v`](three-sobc-rocq/M_1RB0LE_1RC0LD_1RD1RA_1RE0RB_0LA0RF_1LEHHH.v) | Shift-overflow bouncer counter; **merged** in [busycoq#157](https://github.com/ccz181078/busycoq/pull/157) |
| 348 | `1RB0LC_1RC1RE_1RD0RA_0LE0RF_1RA0LD_1LD---` | [`three-sobc-lean4/`](three-sobc-lean4/) (`BB.Spec.bb6_348`) | [`three-sobc-rocq/M_1RB0LC_1RC1RE_1RD0RA_0LE0RF_1RA0LD_1LDHHH.v`](three-sobc-rocq/M_1RB0LC_1RC1RE_1RD0RA_0LE0RF_1RA0LD_1LDHHH.v) | Shift-overflow bouncer counter; **merged** in [busycoq#157](https://github.com/ccz181078/busycoq/pull/157) |
| 126 | `1RB0RF_1LC1LF_1RD1LC_---1RE_0RC1RF_1RA0LB` | [`machine-126-lean4/`](machine-126-lean4/) | — | Independent replay only; prior Lean proof found at [hugolikesC/BB6-research#1](https://github.com/hugolikesC/BB6-research/issues/1) (2026-12-15) |

## Subdirectories

- **[`three-sobc-lean4/`](three-sobc-lean4/)**: Self-contained Lean 4.16.0 proofs (zero Mathlib, zero external dependencies) with verification scripts, spacetime SVGs, and clean build logs.
- **[`three-sobc-rocq/`](three-sobc-rocq/)**: 100% constructive, axiom-free Rocq/Coq 8.18.0 translations targeting [`ccz181078/busycoq`](https://github.com/ccz181078/busycoq) (`BB6` branch), independently audited with `coqchk`.
- **[`machine-126-lean4/`](machine-126-lean4/)**: Standalone Lean 4.16.0 proof for machine `#126`, preserved strictly as an independent verification replay with no priority claim.
