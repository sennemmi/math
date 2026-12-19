# Zenodo v2 Release Notes

- **Concept DOI**: `10.5281/zenodo.25367116` (v1 DOI: `10.5281/zenodo.25367117`; use **New version** under the Concept DOI to mint v2).
- **Title**: *Effective rainbow transversals for Sun's distinct-powers conjecture*
- **Creator**: Derong Li (`Li, Derong`), Hohai University, ORCID: `0009-0003-6283-1264`
- **Publication date**: `2026-12-19`
- **Resource type**: Preprint / Publication (with companion Lean 4 formalization & reproducibility archive)
- **Version**: `v2`
- **License**: MIT License (code/artifacts) / CC BY 4.0 (preprint)
- **Keywords**: distinct powers; Kourovka Notebook 20.100; rainbow matchings; transversals; finite abelian groups; effective bounds; Lean 4

## English Description (Ready to paste into Zenodo v2)

Version 2 substantially extends v1 (which formalized the non-effective asymptotic Sun distinct-powers theorem in Lean 4 conditional on Müyesser–Pokrovskiy Theorem 1.4) by providing:

1. **Unconditional Lean 4.33.1 formalizations** (zero `sorry`, zero `native_decide`, only `[propext, Classical.choice, Quot.sound]`):
   - **Arbitrary groups, $n = 8$** (`SunDistinctPowers.distinct_powers_eight_arbitrary`): 628/628 cold-rebuilt modules, eliminating all external search hypotheses.
   - **All-prime interval two-hole theorem** (`DensePrime.twoHole_all_primes`, $p \ge 7$): 90/90 cold-rebuilt modules (273 axiom reports).
   - **Unconditional linear modulus envelope** (`DensePrime.LinearEnvelope.rainbow`, $k \ge 16{,}000$, $d > 64k$): 27/27 cold-rebuilt modules (58 axiom reports), alongside the signed-lift ($d > 2(k-1)^{2k}$), quadratic-envelope ($k \ge 4096$, $d > (k-1)^2$), $\mathbb{F}_2^d$ small-hole ($t \in \{1,2,3\}$), and two-partition totally unimodular fiber engines.
2. **Self-contained effective preprint (`main_v2.pdf`, 34 pp. + `supplement.pdf`, 5 pp.)**:
   - Explicit single-exponential threshold $n \ge 2^{358}$ for Sun's distinct-powers conjecture in arbitrary groups without invoking Müyesser–Pokrovskiy, regularity, or absorption black boxes (plus unconditional closure for all $1 \le n \le 11$ via exhaustive finite positive certificates, and all $n \ge 1$ when every nonidentity element has infinite order).
   - Effective near-full transversal theorem for arbitrary finite abelian groups ($N \ge 2^{358}$ with $t \le N^{1/2 + 0.0767659}$; $N \ge 2^{6{,}000{,}000}$ with $t \le N^{1/2 + 6/59 + 1/500000}$), explicitly crediting Müyesser–Pokrovskiy (2025, *Invent. Math.*, Theorem 1.4) for the qualitative classification.
   - Complete classification of rainbow matchings in cyclic groups $C_{2\ell}$ ($\ell$ odd prime), unconditional all-prime three-hole matching ($p \ge 5$), five-edge linear envelope $d > (3+\epsilon)k$, global composite scheduling from $n \ge 42{,}901$, and characteristic-2 saturated-lattice criteria for composite moduli.
3. **Corrections to v1**: Fixes the Lemma 5 pairwise-sum wording, the $P_1$ prime factorization typo ($2^{13} 3^4 \cdots$), Remark 8 / Section 6 / Proposition 9 wording, and reference [1] publication year (`2021`).

All verification boundaries between Lean 4 kernel checking, exhaustive finite positive certificates, and written proofs are stated explicitly. The full conjecture at intermediate set sizes $12 \le n < 2^{358}$ remains open.
