# A second start of a six-state renewal machine

> **Prior-art note:** After preparing this package, a prior independent Lean 4.19.0 proof using the same cyclic relabeling and 230-step entry into `D400.recurrence` was found at [hugolikesC/BB6-research#1](https://github.com/hugolikesC/BB6-research/issues/1) (posted 2026-12-15 by `@mcyydsalt-max`). This repository is kept as an independent Lean 4.16.0 verification and replay only, with no claim of priority.

**Decision: never halts from the blank, two-sided tape.** The machine is
`1RB0RF_1LC1LF_1RD1LC_---1RE_0RC1RF_1RA0LB`, one-based line 126 of the
[515 list](https://wiki.bbchallenge.org/w/images/0/07/BB6_holdouts_515.txt),
line 170 of the [663 list](https://wiki.bbchallenge.org/w/images/6/69/BB6_holdouts_663.txt).
The two machines below have different blank-start runs; the proof does **not**
infer a decision from a table isomorphism alone.

## Proof

1. Rename A,B,C,D,E,F to B,C,D,E,F,A. The 12 raw transitions are exactly
   those of [line 400](https://github.com/hugolikesC/BB6-research/blob/81a9433745c34448fa9b9a43345f40bcca8596b5/teams/D/Classification400.md)
   in that naming. In particular, our initial state maps to B, **not** A.
   `Fellow.Spec.bitLaw` checks both symbols in all states directly on
   the parsed string. `oneStep` and `allSteps` carry it to arbitrary times.
2. After exactly 230 transitions, the original head is at -6, in state B,
   reading a blank, with no ones further left. Its right half is exactly
   `01010101011101110101` followed by blanks. In the renamed system the
   state is C. `Fellow.arrive` checks this cut as 23 ten-step equations.
   The absolute coordinate is independently checked in Python; the Lean
   cut abstracts away the translation, on the unbounded tape.
3. In the notation of the linked proof, a=01, d=0111 and z=0101 followed
   by blanks. Our checkpoint is C(a^4 d d z) = C(sep(1,d z)).
   The suffix has A(z)=1 and A(d z)=3. With k=1 we have
   2^k ≤ 3+1 and 3 < 3·2^k. The exceptional zero case does not arise.
   Thus this is in the renewal invariant (`Fellow.inside`).
4. Apply the general positive-duration renewal theorem
   `D400.recurrence` at this new cut, not the published blank-start
   theorem for line 400. Inductively there is a nonhalting configuration
   at or after any given step. Halting is absorbing, so every earlier
   step is nonhalting. `Audit400.simulate` identifies the two half-tapes
   with the integer-indexed tape. The final theorem is

```lean
Fellow.Spec.bb6_126 (n : Nat) :
  (Fellow.Spec.after "1RB0RF_1LC1LF_1RD1LC_---1RE_0RC1RF_1RA0LB" n).state < 6
```

## Replaying

Use Python 3.10+ (standard library only) and Lean 4.16.0, commit 128a1e6b0a82.
In the proof directory:

```
python verify.py --fetch --lean /path/to/lean --tamper --out replay.json
```

For offline replay, omit `--fetch` and place the three pinned source files
below in `upstream/`, and the original 515 list at `upstream/nov515.txt`
(or use `--snapshot PATH`). No Mathlib, no Lake, no binary
proof caches. The verifier checks SHA-256 hashes, audits imports, independently
simulates the prefix, and rebuilds all five source modules in a fresh temporary
directory. It checks the axiom report and requires rejection of changes to
the start, checkpoint, value, state map, machine input, conclusion and blank tape.
The seven mutations are sanity tests, not the basis for the theorem.

## Attribution and scope

The recurrence, its proof, and the two previous-machine semantics come from
[hugolikesC/BB6-research, teams/D](https://github.com/hugolikesC/BB6-research/tree/81a9433745c34448fa9b9a43345f40bcca8596b5/teams/D):
`Safe400.lean`, `Potential400.lean`, `Audit400.lean`. These are external
source dependencies pinned by hash in `verify.py`. The only compatibility
change in the temporary build is narrowing `import Std` to `import Init`.
New work is the state transfer, the 230-step checkpoint and invariant witness,
the all-time composition, and its independent verification harness.
The public [ledger](https://github.com/hugolikesC/BB6-research/blob/81a9433745c34448fa9b9a43345f40bcca8596b5/frontier/ledger.csv)
distinguishes lines 126 and 400. This package proves a statement for the
identified input, not publication priority, community acceptance, or BB(6).
