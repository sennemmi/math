import Six221Part4_225

import Six221Part8_450

import Six221Part16_900

import Six221Part225_4

import Six221Part450_8

import Six221Part900_16

namespace SunDistinctPowers.EightLocal.SeedChecker

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem pairs_eq : productPairs 6 221 4 = [(4, 225), (8, 450), (16, 900), (225, 4), (450, 8), (900, 16)] := by decide

theorem six_unit_matching_221 (x : Fin 6 → (ZMod 221)ˣ)
    (hx : Function.Injective x) :
    ∃ σ : Equiv.Perm (Fin 6), Function.Injective (fun i => residueCell x i (σ i)) := by
  have hmin : 9 < Nat.minFac 221 := by
    have hp := Nat.minFac_prime (by decide : 221 ≠ 1)
    have hb := Nat.minFac_dvd 221
    by_contra! hc
    generalize he : Nat.minFac 221 = p at hp hb hc
    have ha := hp.two_le
    interval_cases p <;> revert hb <;> decide
  apply six_unit_matching_of_simple_seed_bound (by decide) hmin _ x hx
  apply certificate_of_pair_checks
  intro p hp
  rw [pairs_eq] at hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl
  · exact bound_221_4_225
  · exact bound_221_8_450
  · exact bound_221_16_900
  · exact bound_221_225_4
  · exact bound_221_450_8
  · exact bound_221_900_16


#print axioms six_unit_matching_221

end SunDistinctPowers.EightLocal.SeedChecker
