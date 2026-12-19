# Independent audit of the §3.4(ii) release

**December 19, 2026.** The audit used the synchronized project snapshot
identified by the source and certificate hashes below. It proceeded in this
order: provenance and source signatures, independent finite replays, and a
check of the written proofs before drafting the manuscript. The Lean build and its cache were not
touched. Claims below distinguish the observed historic receipt from this
release's fresh checks.

## 1. Lean provenance and source signatures

- The archived empty project-cache receipt reports 100 of 100 modules passed,
  100 rebuilt, zero failed, 152.2 seconds. The 100 distinct module names in
  the receipt are exactly the 100 source filenames, and its ordinals are
  1 through 100 without gaps. The number of source directives and the number
  of unique printed declarations are both 87. Each receipt was checked:
  83 list propext, Classical.choice and Quot.sound; three list propext and
  Quot.sound; one lists only propext. The last four are accepted subsets, not
  missing declarations or extra axioms. Source and receipt scans found no
  proof placeholders, native proof oracle, or local unchecked axiom
  declarations; no new compilation is claimed.
- 96 source files match the historical SHA-256 directly in the synchronized
  checkout. CubeCertificates.lean matches after putting CRLF on every line.
  The three auxiliary files C34FiniteLopsided.lean,
  C34PermutationCoupling.lean and C34RainbowMatching.lean match after
  restoring CRLF on the final line only. All 100 thereby match the archived
  SHA-256 exactly; no Lean text was edited. A separate manifest fixes their
  LF-normalized checkout bytes. The checked-in full log also uses LF:
  SHA-256 525c73a2c7d2bb51a562f27d104ca55fcfa4df76e6f70e408311ed2459fce057.
  Restoring CRLF on every line matches the historical
  7fb80f24b160881639e9f008b201d79910740b29bb86a584cfca897e27949562.
  The release-safe transcript extracts the module, axiom and summary lines
  exactly; it is not presented as the original full log.
- The top-level size-four declaration is Sun34.four in SizeFour.lean (two
  finite sets, each of cardinality four, and an additive commutative group).
  Sun34.DAG.Cert.sound takes a certificate, an additive map, two injectivity
  hypotheses on the evaluated labels and the vanishing premise for the input
  relations. Generic soundness and the particular size-four proof do not
  supply a size-five Lean proof.
- Sun34.torsion_killed_by_two takes the hypothesis that every finite-additive-
  order element is killed by two and two injective Fin n labels. Its BothSame
  conclusion uses one permutation. Sun34.Binary.binary takes injective finite
  labels and two doubled-image cardinality bounds of two; there is no common
  subgroup hypothesis.
- Sun34.smallCosetsSets takes finite sets of equal size, a shared finite
  subgroup of order at most five, two offsets and the pointwise coset
  inclusions. Sun34.cubeCosetsSets takes an injective additive homomorphism
  from the common subgroup to Geometry.E, not a rank hypothesis on the
  ambient group. The labelled global statements are Sun34.Elementary.rankThree
  (CubeStructural.lean; geometric local proof) and Sun34.Cube.global
  (CubeMain.lean; separate certificate-based local proof); both require
  both input enumerations to be injective and two coset inclusions.
- Sun34.Differential.forward takes a finite linearly ordered index type with
  cardinality at least three, an injective row labelling, the row/column
  trip-count upper bounds R,C, and 8(R+C) <= n(n-1). The column labelling is
  not required to be injective. The column-difference sign in the source
  agrees with the manuscript's load by reversal of ordered pairs.
  Sun34.Rectangle.extendEither assumes both labels injective, projected
  blocks separated from each other and from the complement, ordered
  doubled-label equality across the selected blocks, and constant projected
  doubles on both whole inputs. It extends a chosen orientation on the
  complement, not a converse. Sun34.Dominance.galeRyser assumes antitone
  row quotas, column multiplicities bounded by the number of rows, all
  prefix inequalities and equality of totals.
- Sun34.Quota.comparable takes the explicit OddPart.FiniteOddSnevily
  parameter, an exponent-two factor E, a factor Q with injective doubling,
  two injective labels, sorted row enumerations and the dominance
  disjunction. Sun34.twoPrimarySets takes the same published input, the
  premise 4x = 0 implies 2x = 0, at most one nonzero involution and equal
  finite cardinalities. At most one involution alone is insufficient for
  that statement's hypotheses. Sun34.Alon.commonPrime takes Theorem12
  explicitly, together with prime subgroup cardinality, injective labels
  and the two coset inclusions; this is not an extra declared axiom.

## 2. Fresh exact replay

All eleven top-level Python scripts in the conjecture directory ran in an
isolated directory. The three historical Lean exporters are generators,
not checks; they were not run and the archived Lean sources were not changed. The
archived size-four certificate passed (773 nodes, 298 splits, 475
contradictions, 1,788 edges). The four tamper tests rejected the mutations;
the C4 and C2 x C2 mask/multiplicity tests each checked 191 cases. The
size-four generator, packer and checker also completed independently.

The synchronized snapshot tracks the size-five generator and status files,
not the full size-five certificate. The Python status is a timed-out
attempt, not evidence. The C++17 generator completed anew; the Python
packer produced 34,978,516 bytes with SHA-256
71ffe4828ee773b350311beb6f4512c765f8a373298b28b58963e4c705cca1b9,
matching the documented certificate. The separate exact checker accepted
41,074 nodes, 17,496 splits, 23,578 contradictions and 174,960 edges.
It uses only integer linear combinations, so the argument is valid in
every additive abelian group, including infinite groups and arbitrary
torsion. It never cancels an integer factor in the ambient group. This is
not a Lean replay. The original Python checker uses assertions, including
its own check for optimization; those assertions themselves disappear
under -O. Use the release verifier or an ordinary unoptimized interpreter.
The release verifier rejects optimized execution with an explicit check.

The cube generator and checker covered 45 row translation classes and
5,162 prescribed histograms with explicit outputs. The local enumeration
covered 13, 35, 39 and 45 classes for C6, C8, C4 x C2 and C2^3,
respectively, with the specified C6 and C8 local obstructions reproduced.
The mixed generator reproduced the input file byte for byte. Coordinate
replay checked 1,760 of 1,760 stored permutations (1,756 forward and four
reverse, as stored, not exclusive orientation counts); the two-side
periodicity tally was 17, 134 and 1,609 for zero, one and two sides.
The LF and historical CRLF hashes of the mixed witness TSV are respectively
2308d3e83457466177dd83b027cbbf56e005d8bdbd1c29c71d4720de400abd6d
and f8baedb3882b6a5dfd141d8adaa80e3c5978d94e05674fbf8a4f32bd2ea13760.
The separate resampled witness file yielded 104 of 104.
These are exact checks on finite fixtures, not an exhaustive test of the
original conjecture. The older aggregate probe totals were not
independently replayed and are not used as proof or claimed as new tests.

## 3. Review of the written proofs

- **Orbit and subgroup reductions.** In a finite translation cycle a
  closed selection occupies all or none of that cycle; incomplete orbits
  furnish every count from zero through their combined size. In the
  order-four double-failure branch both the total and the relevant label
  quota are even, forcing zero residual non-full rows if that quota
  fails. The two full-block orientations are compatible on the same
  reflection bijection. Alon's multiset theorem applies strictly below
  the prime p; full blocks are handled before invoking it, not by extending
  it to p. The small primes have independent local Lean checks.
- **Cube.** Reviewed k=1 through 8 (the empty case is vacuous).
  At k=5, the three colors after translation span at most a plane.
  At k=6, quotient by the difference of the two missing rows; at k=8,
  quotient by the sum of the four paired representatives if nonzero.
  In the three-row and seven-row arguments the assigned output and the
  assigned label travel with the entire row translation before the
  auxiliary row is removed. The parity inequality bounds odd color
  multiplicities by odd row blocks, not by the number of all blocks.
  The same orientation is used in every block.
- **Gale--Ryser and odd order.** Work in the subgroup generated by the
  finite inputs, then split the finitely generated group as
  E plus a free part and odd torsion. Use an odd prime that preserves
  pairwise distinct inputs on each side of a local Snevily instance; if
  appropriate choose a single prime large enough for all finitely many
  applications. Distinct sums in the quotient imply distinct original
  sums. An input multiset is not put into Snevily's theorem; the quota
  matrix first supplies distinct odd-part coordinates within each row.
- **Local lemma.** Bad events fix two edges of a uniform permutation.
  The two successive pinning maps have constant fibre sizes n and n-1.
  Occurring non-neighbours retain their edges. The resulting conditioned
  avoidance probability is at most the unconditioned probability, giving
  the needed upper bound on the conditional probability of the bad event
  by Bayes' rule. The count 2(L_r+L_c) is a *closed* neighbourhood bound.
- **Asymptotics.** Use Kim--Kuehn--Kupavskii--Osthus Theorem 5.1(ii), not
  the near-spanning conclusion in part (i) or Theorem 5.2. Specialize to
  the single edge in two equal parts, d=1 and alpha=delta. With
  c_delta=eta^2/16, the maximum deleted degree is at most c_delta n;
  on a large subrectangle the missing density is at most c_delta/eta,
  because the per-vertex degree bound applies to every row. Thus the
  remaining graph is (eta,1)-superregular in the cited definition.
  Heavy-color overlaps are on labelled columns; their doubling fibres
  account for two powers of K_B in the energy estimate and the number of
  heavy colors accounts for the third. Choose delta first, then the
  constants and the lower threshold on n. Near-fourfold closure holds
  for every pair of heavy colors, but it does not imply a coset
  classification. The two exceptional cases of Müyesser--Pokrovskiy
  Theorem 1.4 admit reverse matchings; it is applied only when the doubled
  input is genuinely a set of n points.
- **Fixed H.** Transposing complete rectangles has one direction-independent
  bijection; only extension from the complement is used, so the text
  makes no converse claim. The derivative of the histogram polynomial
  gives t h (t+1)^s/2. Taking max(M,h^2+3) preserves n>=4 throughout.
  Substitution gives 810 for C6 and 4536 for C8. The exact integer
  inventory connects independently feasible blocks to named input
  elements with the right color, and all refined type multisets can be
  realized in the doubled-period extension with enough distinct
  elementary two-group tags. Neither bounded search has been performed.

**Bibliographic corrections.** Sun's arXiv v9 and published version are
titled *Some new problems in additive combinatorics*; Remark 3.4(ii)
records the earlier A=B, n=4 result. The rainbow paper was first posted in
2018, its cited v3 is from 2019 (Theorem 5.1(ii)), and the journal issue is
2020. Arsovski's paper is *Israel J. Math.* 182 (2011), 505--508,
doi:10.1007/s11856-011-0040-6. The article uses Alon's Theorem 1.2, not the
two-set-only Theorem 1.1. No priority or general n>=6 result is asserted.
