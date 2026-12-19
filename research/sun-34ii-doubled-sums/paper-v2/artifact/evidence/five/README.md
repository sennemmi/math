# Five-point Lean archive

The source snapshot was recorded at commit `9a794d5d3cd35273b76588103bcb5be9424e7517`. The proof files and the cold transcript were unchanged at `08f1680dc5c042a4b67452c6be57b81f28d03fc3`. Everything required to inspect the project-specific sources and the filtered transcript is included here. The original repository is private.

## Scope

- [CGenFiveComplete.lean](lean/CGenFiveComplete.lean) concludes `Sun34.PaperC.Five.five_labelled` for two injective lists on `Fin 5` and `Sun34.PaperC.Five.five` for two finite sets of cardinality five. The group is an arbitrary additive commutative group. [Basic.lean](lean/Basic.lean) defines the single global choice of direction.
- [CGenFiveModel.lean](lean/CGenFiveModel.lean) supplies the model and the implication from the root. The generated project sources include the complete root derivation. The original search software is unnecessary to inspect these proofs.
- For six points the paper uses the size-five result, its own normalization argument and the separate complete integer replay. This archive does not establish a six-point theorem in Lean.

## Provenance and dependencies

The historical project used `leanprover/lean4:v4.33.1` with preinstalled Mathlib. The historical Mathlib commit is absent from the records. This prevents a claim of identical reconstruction of the external environment. The eight direct external imports are Mathlib.Algebra.Group.Basic, Mathlib.Algebra.Group.Hom.Basic, Mathlib.Algebra.Group.Prod, Mathlib.Algebra.Module.Basic, Mathlib.Data.Fin.VecNotation, Mathlib.Data.Finset.Card, Mathlib.Data.Fintype.EquivFin and Mathlib.Tactic.

All 111 local modules are in `lean/`, including Basic and IntegerDAG shared with the original project. `SOURCES.txt` records their individual SHA-256 values. The retained receipt lists modules in dependency order. In a compatible Lean and Mathlib project these modules can be checked as top-level modules with the directory containing them on the source path and CGenFiveComplete as the final target. Run the five-point build in its own project to avoid duplicate module names from the other runs.

The original full log `c64_five_clean.log` has SHA-256 `0457f8113a191c52beac9809d50ff9225b8b05d76b983b6f92245d93e53d9baf`. The supplied `receipt.txt` preserves its module results, all axiom reports, summary and exit status. Machine paths, synchronization details and three linter warnings are omitted. All 111 local modules were reported rebuilt with no failures in 866.7 seconds.

Of the 102 printed reports, 98 list the three standard axioms, two list propext and Quot.sound, one lists Quot.sound alone and one reports no axioms. Both final declarations list propext, Classical.choice and Quot.sound. The single zero-axiom declaration is `Sun34.PaperC.DAG.others_separate`.

Run `python -B verify.py --integrity` from the main package directory. This audits the module hashes, import closure, ordering and axiom reports, and replays the independent Python checks. It does not invoke Lean.
