import SevenEightSevenAllowed
import SevenEightEightAllowed

namespace SunDistinctPowers.EightLocal

theorem mixed_finite_seven_eight_coverage : MixedFiniteSevenEightCoverage := by
  intro m d hm hd hmin _
  obtain h7|h8 : m.val=7 ∨ m.val=8 := by have := m.isLt; omega
  · rw [h7]
    exact seven_unit_matching_all_allowed hd hmin
  · rw [h8]
    exact eight_unit_matching_all_allowed hd hmin

#print axioms mixed_finite_seven_eight_coverage
end SunDistinctPowers.EightLocal

namespace SunDistinctPowers

theorem distinct_powers_eight_arbitrary {G : Type*} [Group G]
    (h : ∀ g : G, ¬ (2 ≤ orderOf g ∧ orderOf g ≤ 9))
    (a : Fin 8 → G) (ha : Function.Injective a) :
    ∃ σ : Equiv.Perm (Fin 8), Function.Injective (fun i => a (σ i) ^ (i.val + 1)) :=
  EightLocal.distinct_powers_eight_of_seven_eight_coverage h
    EightLocal.mixed_finite_seven_eight_coverage a ha

#check distinct_powers_eight_arbitrary
#print axioms distinct_powers_eight_arbitrary
end SunDistinctPowers
