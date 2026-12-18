# Constructive Rocq / Coq Proofs for Three BB(6) Holdouts

These three files are constructive, axiom-free Rocq/Coq 8.18.0 proofs of non-halting for three Shift-Overflow Bouncer Counter `BB(6)` holdout machines, **merged** into `ccz181078/busycoq` (`BB6` branch, commit `39b1d68`) via [PR #157](https://github.com/ccz181078/busycoq/pull/157):

- `M_1RBHHH_0RC0LA_1LD0RB_1LE0RF_1LF1LC_1LB0LD.v` (515-list `#59`, 1798 lines)
- `M_1RB0LE_1RC0LD_1RD1RA_1RE0RB_0LA0RF_1LEHHH.v` (515-list `#73`, 121 lines)
- `M_1RB0LC_1RC1RE_1RD0RA_0LE0RF_1RA0LD_1LDHHH.v` (515-list `#348`, 69 lines)

## Verification

All three proofs are designed to be built inside [`ccz181078/busycoq`](https://github.com/ccz181078/busycoq) (`BB6` branch, under `verify/`):

```bash
# Inside a busycoq checkout on the BB6 branch with Coq 8.18.0:
coqc -Q theories BusyCoq -Q verify Verify verify/M_1RBHHH_0RC0LA_1LD0RB_1LE0RF_1LF1LC_1LB0LD.v
coqc -Q theories BusyCoq -Q verify Verify verify/M_1RB0LE_1RC0LD_1RD1RA_1RE0RB_0LA0RF_1LEHHH.v
coqc -Q theories BusyCoq -Q verify Verify verify/M_1RB0LC_1RC1RE_1RD0RA_0LE0RF_1RA0LD_1LDHHH.v

# Independent kernel check:
coqchk -R theories BusyCoq -R verify Verify \
  Verify.M_1RBHHH_0RC0LA_1LD0RB_1LE0RF_1LF1LC_1LB0LD \
  Verify.M_1RB0LE_1RC0LD_1RD1RA_1RE0RB_0LA0RF_1LEHHH \
  Verify.M_1RB0LC_1RC1RE_1RD0RA_0LE0RF_1RA0LD_1LDHHH
```

Each `nonhalt` theorem reports `Closed under the global context` under `Print Assumptions`, with zero `Admitted`, zero axioms, and zero `native_compute`.
