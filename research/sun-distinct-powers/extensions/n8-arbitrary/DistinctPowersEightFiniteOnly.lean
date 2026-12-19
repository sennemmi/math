import EightShortCutoff
import DistinctPowersEightCoverage

namespace SunDistinctPowers.EightLocal

/-- The only remaining premise is a genuinely finite modular statement.
The above-cutoff reduction is now a proved theorem. -/
theorem distinct_powers_eight_of_mixed_finite_coverage {G : Type*} [Group G]
    (h : ∀ g : G, ¬ (2 ≤ orderOf g ∧ orderOf g ≤ 9))
    (hF : MixedFiniteCoverage) : SunDistinctPowers.DistinctPowersAt 8 G := by
  intro a ha
  exact distinct_powers_eight_of_split_coverage h a ha hF mixed_above_cutoff_proved

#print axioms distinct_powers_eight_of_mixed_finite_coverage
end SunDistinctPowers.EightLocal
