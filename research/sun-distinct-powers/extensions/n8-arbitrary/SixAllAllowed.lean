import SixCandidateReduction
import SixProjectionEleven
import SixMixedHead221
import SixMixedShard247
import SixMixedShard299
import SixMixedIntermediateAudit
import DistinctPowersEightFiniteOnly

namespace SunDistinctPowers.EightLocal
open SeedChecker

private theorem at_prime_square {p : ℕ} [Fact p.Prime] (hp : 9 < p) :
    ConsecutiveUnitMatching (p^2) 6 := by
  intro x hx
  exact SunPower.ScaledValuation.six_prime_power_local (p:=p) (k:=1) hp
    (fun i => (x i : ZMod (p^2))) (Units.val_injective.comp hx)

private theorem at_eleven_factor {d : ℕ} (h : 11 ∣ d) : ConsecutiveUnitMatching d 6 :=
  fun x _ => six_matching_of_eleven_dvd h x

theorem matching_from_six_candidate_list {d : ℕ} (h : d ∈ sixCompositeCandidates) :
    ConsecutiveUnitMatching d 6 := by
  simp only [sixCompositeCandidates,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact at_eleven_factor (by decide)
  · exact at_eleven_factor (by decide)
  · letI : Fact (Nat.Prime 13) := ⟨by norm_num⟩
    exact at_prime_square (p:=13) (by decide)
  · exact at_eleven_factor (by decide)
  · exact at_eleven_factor (by decide)
  · exact six_unit_matching_221
  · exact six_unit_matching_247
  · exact at_eleven_factor (by decide)
  · exact six_unit_matching_299
  · exact at_eleven_factor (by decide)
  · exact six_unit_matching_323
  · exact six_unit_matching_391
  · exact at_eleven_factor (by decide)
  · exact at_eleven_factor (by decide)
  · exact at_eleven_factor (by decide)
  · exact six_unit_matching_481
  · exact at_eleven_factor (by decide)
  · letI : Fact (Nat.Prime 23) := ⟨by norm_num⟩
    exact at_prime_square (p:=23) (by decide)
  · exact six_unit_matching_551
  · exact six_unit_matching_589
  · exact at_eleven_factor (by decide)
  · exact six_unit_matching_899
  · exact six_unit_matching_1079
  · exact six_unit_matching_1271

theorem six_unit_matching_of_checked_candidates (H : SixCandidateRange)
    {d : ℕ} (hd : 1 < d) (hmin : 9 < d.minFac) : ConsecutiveUnitMatching d 6 := by
  intro x hx
  by_contra hn
  exact hn (matching_from_six_candidate_list
    (six_failure_in_checked_product_candidates H hd hmin x hx hn) x hx)

def MixedFiniteSevenEightCoverage : Prop :=
  ∀ (m : Fin 9) (d : Fin 32768), 7 ≤ m.val → 1 < d.val → 9 < d.val.minFac →
    ¬ PositivePrimePower d.val → ConsecutiveUnitMatching d.val m.val

theorem distinct_powers_eight_of_seven_eight_coverage_and_six_table {G : Type*} [Group G]
    (h : ∀ g : G, ¬ (2 ≤ orderOf g ∧ orderOf g ≤ 9))
    (H : SixCandidateRange) (H7 : MixedFiniteSevenEightCoverage) :
    SunDistinctPowers.DistinctPowersAt 8 G := by
  apply distinct_powers_eight_of_mixed_finite_coverage h
  intro m d hm hd hmin hpp
  obtain h6|h7 : m.val = 6 ∨ 7 ≤ m.val := by omega
  · rw [h6]
    exact six_unit_matching_of_checked_candidates H hd hmin
  · exact H7 m d h7 hd hmin hpp

#print axioms matching_from_six_candidate_list
#print axioms six_unit_matching_of_checked_candidates
#print axioms distinct_powers_eight_of_seven_eight_coverage_and_six_table
end SunDistinctPowers.EightLocal