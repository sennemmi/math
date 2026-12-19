import SevenEightMatch_7_143
import SevenEightMatch_7_187
import SevenEightMatch_7_209
import SevenEightMatch_7_221
import SevenEightMatch_7_247
import SevenEightMatch_7_253
import SevenEightMatch_7_319
import SevenEightMatch_7_323
import SevenEightMatch_7_341
import SixResidueFinal
namespace SunDistinctPowers.EightLocal
theorem seven_mixed_unit_matching {d : ℕ}
    (hd : 1<d) (hmin : 9<d.minFac) (hpp : ¬ PositivePrimePower d) : ConsecutiveUnitMatching d 7 := by
  intro x hx
  change ∃ σ : Equiv.Perm (Fin 7), Function.Injective (fun i => residueCell x i (σ i))
  by_contra hn
  have hm : (7:ℕ)=7 ∨ (7:ℕ)=8 := by decide
  have hc := r78_mixed_failure_is_candidate_basic hm hd hmin hpp (r78_seven_no_doubling_premise _) x hx hn
  change d ∈ ([143, 187, 209, 221, 247, 253, 319, 323, 341] : List ℕ) at hc
  rcases List.mem_cons.mp hc with rfl|hrest0
  · exact hn (r78_match_7_143 hd hmin hpp x hx)
  rcases List.mem_cons.mp hrest0 with rfl|hrest1
  · exact hn (r78_match_7_187 hd hmin hpp x hx)
  rcases List.mem_cons.mp hrest1 with rfl|hrest2
  · exact hn (r78_match_7_209 hd hmin hpp x hx)
  rcases List.mem_cons.mp hrest2 with rfl|hrest3
  · exact hn (r78_match_7_221 hd hmin hpp x hx)
  rcases List.mem_cons.mp hrest3 with rfl|hrest4
  · exact hn (r78_match_7_247 hd hmin hpp x hx)
  rcases List.mem_cons.mp hrest4 with rfl|hrest5
  · exact hn (r78_match_7_253 hd hmin hpp x hx)
  rcases List.mem_cons.mp hrest5 with rfl|hrest6
  · exact hn (r78_match_7_319 hd hmin hpp x hx)
  rcases List.mem_cons.mp hrest6 with rfl|hrest7
  · exact hn (r78_match_7_323 hd hmin hpp x hx)
  rcases List.mem_cons.mp hrest7 with rfl|hrest8
  · exact hn (r78_match_7_341 hd hmin hpp x hx)
  cases hrest8
theorem seven_unit_matching_all_allowed {d : ℕ} (hd : 1<d) (hmin : 9<d.minFac) :
    ConsecutiveUnitMatching d 7 := by
  by_cases h : PositivePrimePower d
  · obtain ⟨p,k,hp,hp9,rfl⟩ := h
    letI : Fact p.Prime := ⟨hp⟩
    intro x hx
    exact SunPower.ScaledValuation.seven_prime_power_local (p:=p) (k:=k) hp9
      (fun i => (x i : ZMod (p^(k+1)))) (Units.val_injective.comp hx)
  · exact seven_mixed_unit_matching hd hmin h
#print axioms seven_unit_matching_all_allowed

def MixedFiniteEightCoverage : Prop :=
  ∀ d : Fin 32768, 1<d.val → 9<d.val.minFac → ¬ PositivePrimePower d.val →
    ConsecutiveUnitMatching d.val 8

theorem distinct_powers_eight_of_eight_coverage {G : Type*} [Group G]
    (h : ∀ g : G, ¬ (2 ≤ orderOf g ∧ orderOf g ≤ 9))
    (h8 : MixedFiniteEightCoverage) : SunDistinctPowers.DistinctPowersAt 8 G := by
  apply distinct_powers_eight_of_seven_eight_coverage h
  intro m d hm hd hmin hpp
  obtain h7|h8m : m.val=7 ∨ m.val=8 := by have := m.isLt; omega
  · rw [h7]
    exact seven_unit_matching_all_allowed hd hmin
  · rw [h8m]
    exact h8 d hd hmin hpp

#print axioms distinct_powers_eight_of_eight_coverage
end SunDistinctPowers.EightLocal
