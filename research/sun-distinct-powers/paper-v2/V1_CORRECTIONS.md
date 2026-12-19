# Scope and editorial corrections for a proposed revision

The original v1 sources are unchanged. Do not silently replace their
proof or formalization range by this broader v2 research record.

- In the three-unused-offset argument, any three distinct offsets
  have three distinct pair sums by cancellation. No consecutive
  offset assumption is necessary.
- The exact eight-row diagnostic factorization is
  P1 = 2^13 * 3^4 * 7 * 11 * 17 * 61 * 3257 * 4271 * 380557.
- For the finite collision-pattern / localization construction,
  select the collision pair and integer denominator obstruction
  without specializing T. Specialization belongs after that step.
- The earlier section 6 prime-power statement permits the eight
  weights 1 through 8; it is not an all-width result.
- Read the sorted-coordinate inequality in v1 Proposition 9
  as weak in each coordinate and strict in at least one.
- Cite Sun, Journal of Algebraic Combinatorics 54 (2021), 893–912.
  No claim about an earlier full Lean formalization at seven unless
  independently verified; it is not needed here.
- The complete small-width result in the manuscript uses positive
  C++ certificates up to eleven; the separate 628/628 Lean replay
  is for the arbitrary-group eight result. The two endpoints,
  2^358 and 2^6000000, are analytic written results.
