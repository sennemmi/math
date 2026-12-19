# Lean 4.33.1 verification receipt

The archived empty project-cache run rebuilt and passed 100 of 100
modules, with no failures, in 152.2 seconds. The preinstalled Lean and
Mathlib were retained. The included clean_cloud.log is a release-safe
extraction containing all 100 ordered module pass lines, all 87 unique
axiom receipts, and the final summary. Only the environment-dependent
run header, compiler warnings and their context were omitted.

Every reported dependency is a subset of propext, Classical.choice and
Quot.sound. There are 83 receipts listing all three, three listing
propext and Quot.sound, and one listing propext alone. The source
inventory has no proof placeholders, native proof oracle or custom
axiom declarations. This release does not claim a second Lean build.
Full original run verification can be performed in repository mode;
the standard command for this extracted receipt is:

~~~sh
cd paper-v1
python3 -B verify_v1.py --public-receipt
~~~

LEAN_SHA256SUMS.txt retains the source hashes from the original run.
For portability the archive stores LF sources. Four historical
sources require the exact line-ending restoration reported in
paper-v1/REPRODUCIBILITY.md. This is tracked separately from the
checksums for the released paper files.

Arsovski's and Alon's theorems enter the indicated Lean statements
as explicit arguments, not additional axioms. The size-five check
is an independent integer replay rather than a Lean instance. The
numerical fixed-subgroup bounds and the large-input theorem are
written proofs outside the archived kernel checks.
