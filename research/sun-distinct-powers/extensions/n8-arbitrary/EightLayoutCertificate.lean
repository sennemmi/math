import EightWeightLayouts

namespace SunDistinctPowers.EightLocal

def ValidEightLayout (ns : List ℕ) (blocks : List (List ℕ)) : Prop :=
  blocks.map List.length = ns ∧
  blocks.flatten.Perm [1,2,3,4,5,6,7,8] ∧
  ∀ b ∈ blocks, b ∈ permittedWeights b.length

instance (ns : List ℕ) (bs : List (List ℕ)) : Decidable (ValidEightLayout ns bs) := by
  unfold ValidEightLayout
  infer_instance

def verifiedLayout (ns : List ℕ) : Option (List (List ℕ)) :=
  (allocateEight ns [1,2,3,4,5,6,7,8]).filter (fun bs => decide (ValidEightLayout ns bs))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 15000 in
theorem check_all_eight_layouts :
    (widthCompositions 8).all (fun ns => (verifiedLayout ns).isSome) = true := by decide

theorem valid_layout_exists (ns : List ℕ) (hpos : ∀ i ∈ ns, 0 < i)
    (hsum : ns.sum = 8) : ∃ blocks, ValidEightLayout ns blocks := by
  have hm := mem_compositions_of_pos ns hpos
  rw [hsum] at hm
  have h := List.all_eq_true.mp check_all_eight_layouts ns hm
  unfold verifiedLayout at h
  cases hb : allocateEight ns [1,2,3,4,5,6,7,8] with
  | none => simp [hb] at h
  | some b => exact ⟨b,by simpa [hb,Option.filter] using h⟩

#print axioms check_all_eight_layouts
#print axioms valid_layout_exists
end SunDistinctPowers.EightLocal
