import SevenEightMatch_8_143
import SevenEightMatch_8_187
import SevenEightMatch_8_209
import SevenEightMatch_8_221
import SevenEightMatch_8_247
import SevenEightMatch_8_253
import SevenEightMatch_8_299
import SevenEightMatch_8_319
import SevenEightMatch_8_323
import SevenEightMatch_8_341
import SevenEightMatch_8_377
import SevenEightMatch_8_391
import SevenEightMatch_8_403
import SevenEightMatch_8_407
import SevenEightMatch_8_437
namespace SunDistinctPowers.EightLocal
theorem eight_mixed_unit_matching {d : ℕ}
    (hd : 1<d) (hmin : 9<d.minFac) (hpp : ¬ PositivePrimePower d) : ConsecutiveUnitMatching d 8 := by
  intro x hx
  change ∃ σ : Equiv.Perm (Fin 8), Function.Injective (fun i => residueCell x i (σ i))
  by_contra hn
  have hm : (8:ℕ)=7 ∨ (8:ℕ)=8 := by decide
  have hc := r78_mixed_failure_is_candidate hm hd hmin hpp x hx hn
  change d ∈ ([143, 187, 209, 221, 247, 253, 299, 319, 323, 341, 377, 391, 403, 407, 437] : List ℕ) at hc
  rcases List.mem_cons.mp hc with rfl|hrest0
  · exact hn (r78_match_8_143 hd hmin hpp x hx)
  rcases List.mem_cons.mp hrest0 with rfl|hrest1
  · exact hn (r78_match_8_187 hd hmin hpp x hx)
  rcases List.mem_cons.mp hrest1 with rfl|hrest2
  · exact hn (r78_match_8_209 hd hmin hpp x hx)
  rcases List.mem_cons.mp hrest2 with rfl|hrest3
  · exact hn (r78_match_8_221 hd hmin hpp x hx)
  rcases List.mem_cons.mp hrest3 with rfl|hrest4
  · exact hn (r78_match_8_247 hd hmin hpp x hx)
  rcases List.mem_cons.mp hrest4 with rfl|hrest5
  · exact hn (r78_match_8_253 hd hmin hpp x hx)
  rcases List.mem_cons.mp hrest5 with rfl|hrest6
  · exact hn (r78_match_8_299 hd hmin hpp x hx)
  rcases List.mem_cons.mp hrest6 with rfl|hrest7
  · exact hn (r78_match_8_319 hd hmin hpp x hx)
  rcases List.mem_cons.mp hrest7 with rfl|hrest8
  · exact hn (r78_match_8_323 hd hmin hpp x hx)
  rcases List.mem_cons.mp hrest8 with rfl|hrest9
  · exact hn (r78_match_8_341 hd hmin hpp x hx)
  rcases List.mem_cons.mp hrest9 with rfl|hrest10
  · exact hn (r78_match_8_377 hd hmin hpp x hx)
  rcases List.mem_cons.mp hrest10 with rfl|hrest11
  · exact hn (r78_match_8_391 hd hmin hpp x hx)
  rcases List.mem_cons.mp hrest11 with rfl|hrest12
  · exact hn (r78_match_8_403 hd hmin hpp x hx)
  rcases List.mem_cons.mp hrest12 with rfl|hrest13
  · exact hn (r78_match_8_407 hd hmin hpp x hx)
  rcases List.mem_cons.mp hrest13 with rfl|hrest14
  · exact hn (r78_match_8_437 hd hmin hpp x hx)
  cases hrest14
theorem eight_unit_matching_all_allowed {d : ℕ} (hd : 1<d) (hmin : 9<d.minFac) :
    ConsecutiveUnitMatching d 8 := by
  by_cases h : PositivePrimePower d
  · obtain ⟨p,k,hp,hp9,rfl⟩ := h
    letI : Fact p.Prime := ⟨hp⟩
    intro x hx
    exact SunPower.ScaledValuation.eight_prime_power (p:=p) (k:=k) hp9
      (fun i => (x i : ZMod (p^(k+1)))) (Units.val_injective.comp hx)
  · exact eight_mixed_unit_matching hd hmin h
#print axioms eight_unit_matching_all_allowed
end SunDistinctPowers.EightLocal
