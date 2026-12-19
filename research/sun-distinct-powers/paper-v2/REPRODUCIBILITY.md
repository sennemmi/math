# Reproduction package (v2)

Run compile_v2.ps1 from PowerShell (Tectonic 0.17.0) for the article and
proof supplement. Run verify_v2.ps1 to compare the sources, PDFs and
copied math evidence with SHA256SUMS.txt; run -Create only when knowingly
regenerating a manifest. A successful LaTeX build is not a proof check.

In evidence/, use Python 3 without -O. Suggested order:

- audit-v2/audit_all_v2.py, audit_binary_holes_v2.py and audit_boss_v2.py:
  independent arithmetic, layout and selected finite audits.
- explore-dense-prime/ROUND7_THRESHOLD_358_CHECKS.py and
  ROUND7_STABLE_PAIR_FRONTIER_CHECKS.py: analytic numeric checkpoints and
  selected finite diagrams. These do not prove the infinite argument.
- explore-all-n/composite-finisher/replay_finisher.py: square-board
  thresholds and separate allocation tests. The full mathematical
  square-board argument is COMPOSITE_BOSS_FINALE.md.
- explore-all-n/ROUND7_GROUNDED_ODD_QUOTIENT.md and the adjacent
  ROUND7_ODD_QUOTIENT_CHECKS.py plus its JSON data: odd-index transfer
  proof and certificate structures. The antipodal two-hole proof is in
  explore-dense-prime/ANTIPODAL_SLIVER_PROOF.md.
- audit-v2/replay_cpp.sh under a POSIX shell with a C++17 compiler for
  the complete archived n=6,...,11 finite-positive enumeration. Compare
  with its archived REPLAY_CPP.txt. It is intentionally separate from
  the analytic arithmetic replay, and does not run Lean.

No replay here generates a new arbitrary-group Lean theorem. No evidence
applies to n=12,13 mixed boards or to the full conjecture at all n.
The separately archived Lean 4 two-hole (`90/90` modules, `273` axiom reports) and `d > 64k` linear-envelope (`27/27` modules, `58` axiom reports) clean replays are independent kernel-checked theorems, not a Lean check of the article's full Fourier or three-hole proofs.

## Assertion-to-evidence map

| Claim | Primary proof locations | Replay scope |
|---|---|---|
| A: arbitrary groups, n up to 11 | finite.tex, small_widths.tex, assembly.tex reduction | Exact layout audit + archived 26 C++ runs; n=8 separately in Lean |
| A: n at least 2^358 | frontmatter.tex, assembly.tex, thin.tex, supplement_pool.tex, B | 358 exact numeric and independent audits; not a Lean claim |
| A: all nonidentity elements infinite order | frontmatter.tex | Commensurability and sorting; no finite replay needed |
| B: first and second near-full endpoints | fourier.tex, supplement_fourier.tex, listed analytic records | Exact endpoint replay, selected diagram audits; not universal by enumeration |
| C: C_(2 ell) classification | finite.tex, cyclic_coefficients.tex | Independent harmonic and C6 base audits |
| D: any three holes on F_p^* | assembly.tex, binary and odd-quotient source proofs under evidence/ | 70 projection cases and 229 C6/C12 base orbits freshly audited |
| D: >64k and > (3+epsilon)k | assembly.tex; evidence/explore-all-n/ROUND2_1_LINEAR.md and LARGE_BLOCK_PROOF.md for the clique lemma | Derived lattice and bridge checks; bracketed explicit margins |
| D: 42,901 scheduling | assembly.tex; evidence/explore-all-n/composite-finisher/COMPOSITE_BOSS_FINALE.md | Square-board endpoints and independent allocations only |
| D: saturation families | assembly.tex and evidence/explore-all-n/HALL_TANGENT_CHARACTERS.md | Exact CRT/signature arithmetic, not arbitrary composite matching |


## Detached-package audit and archive policy

The main PDF, companion PDF and evidence directory form the private
archive unit. Use the evidence-relative paths in the index; filenames
cited in the article resolve uniquely in evidence/. Public bibliographic
references in references.tex are ordinary literature citations; they
are not replay inputs. The selected source-proof notes are included
at their original relative locations. Their historical development
links may refer to alternative methods, old threshold versions or
Lean source trees outside this package; this is not a complete mirror
of the development repository or a standalone Lean build distribution.

For `n = 8`, the raw receipt is `r78_bg_n8_clean_1.log` (SHA-256 `af9037325b7f1e4a2c4968b3bf95bc58eba2b0e85f6f20ea1bc0da417b4c7157`). The two-hole (`90/90`, `273` axiom reports) and `d > 64k` linear-envelope (`27/27`, `58` axiom reports) clean receipt bundles are verified by `d1219_check_clean_receipt.py`. The C++ archived `26/26` finite positive certificate receipt was independently verified and recorded in `REPLAY_CPP.txt`.
