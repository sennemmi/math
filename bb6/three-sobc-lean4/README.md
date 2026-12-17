# Three non-halting proofs for the 515-list of BB(6)

**Result.** Starting on the blank two-way infinite tape in state A, none of
the following machines ever enters the halting state. The three proofs share
a positive-return invariant. The proof covers invalid counter thresholds as
well as valid ones; no upper bound on tape size or elapsed time is assumed.

| 1-based row | Standard machine | Lean theorem | First 768 configurations |
|---:|---|---|---|
|59|`1RB---_0RC0LA_1LD0RB_1LE0RF_1LF1LC_1LB0LD`|`BB.Spec.bb6_59`|[SVG](diagrams/bb6_59_spacetime.svg)|
|73|`1RB0LE_1RC0LD_1RD1RA_1RE0RB_0LA0RF_1LE---`|`BB.Spec.bb6_73`|[SVG](diagrams/bb6_73_spacetime.svg)|
|348|`1RB0LC_1RC1RE_1RD0RA_0LE0RF_1RA0LD_1LD---`|`BB.Spec.bb6_348`|[SVG](diagrams/bb6_348_spacetime.svg)|

The source is the [BBChallenge Wiki 515 snapshot](https://wiki.bbchallenge.org/w/images/0/07/BB6_holdouts_515.txt)
listed on [Holdouts lists](https://wiki.bbchallenge.org/wiki/Holdouts_lists).
It is included unchanged as `data/bb6.txt`, SHA-256
`7f61ecb4e75fc8f5a9daf2047dbf10c3c5cf1b9226fecf5cec9d4f4659728dca`.
Rows refer only to this snapshot; use the machine strings as identifiers.
The strings alone are in [machines.txt](machines.txt).
This is a submission for review, not a claim of priority or official acceptance.
The data snapshot is not a live census of unsolved machines.

## Independent replay

Use the official [Lean v4.16.0 release](https://github.com/leanprover/lean4/releases/tag/v4.16.0),
revision `128a1e6b0a82718382f9c39c79be44ff3284547c`. No mathlib,
third-party Lean packages, solver code, network access or precomputed
project objects are needed. From the unpacked directory (Python 3.9+):

    python Proof/verify.py --lean /absolute/path/to/lean --snapshot data/bb6.txt

This checks source hashes, compiles each of 14 source modules in a fresh
directory and verifies the printed axioms of the final theorems. The only
axioms reported are `propext`, `Classical.choice`, and `Quot.sound`.
See [Linux](logs/Linux-check.json) and [Windows](logs/Windows-check.json)
for measurements from clean builds. Timings and working sets depend on the machine.

The **Lean kernel**, not Python, is the proof checker. To bypass every
Python program, take a clean copy containing only the Lean sources from
`Proof/`, then run these commands with the same Lean release:

    cd Proof
    export LEAN_PATH=.
    for m in Word Util Counter Threshold EvalBlock Return Upper Closure Machine Trace Entrance Main Tape Raw; do
      lean -t 0 -j 1 -M 370 -DwarningAsError=true -o "$m.olean" "$m.lean" || exit 1
    done

For a separate low-level control, `python B/check_closed.py` replays the
three raw checkpoints and 81 local contracts, not the infinite argument.
Its optional `--tamper --lean /absolute/path/to/lean` mode checks that
a second clean build succeeds and that four intentional mutations fail.
Run the commands sequentially to keep memory low. The SHA256SUMS file
is a transport-integrity check, not a digital signature.

## Reading guide

1. [Raw.lean](Proof/Raw.lean) states the three results on literal string
   encodings. [Tape.lean](Proof/Tape.lean) defines the parser and head
   motion on an integer-indexed tape, blank input, state numbers A–F = 0–5
   and absorbing halt = 6. Check this small specification first.
2. [CLOSURE.md](CLOSURE.md) explains the two-stack encoding, carry process,
   threshold argument and upper/lower overflow branches. [Machine.lean](Proof/Machine.lean)
   and [Trace.lean](Proof/Trace.lean) prove all required local rules and
   entrances by expanding the actual transition tables.
3. [Closure.lean](Proof/Closure.lean) proves return to the invariant.
   [Main.lean](Proof/Main.lean) establishes non-halting in the equivalent
   zipper semantics. The transfer theorem in Tape proves the equivalence
   on all times; Raw invokes it without any finite search assumption.

Reference for checking community status separately:
[BB(6) individual formal proofs](https://wiki.bbchallenge.org/wiki/BB(6)#Individual_formal_proofs)
and the [community tracking sheet](https://docs.google.com/spreadsheets/d/1mMp8bAcTFT91j7azn72liX8NSTwc2E_ozKnOGTfRCfw/edit?gid=1330361301#gid=1330361301).
