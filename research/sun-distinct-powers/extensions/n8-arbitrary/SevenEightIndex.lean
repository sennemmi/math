import r78_shard_core

namespace SunDistinctPowers.EightLocal.R78

/-- Extract a checked index without asking the elaborator to normalize the
concrete positive-residue list to fill a dependent get-element argument. -/
theorem r78_mem_index {p : List Nat} {x : Nat} (hx : x ∈ p) :
    ∃ i, i < p.length ∧ p[i]! = x := by
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hx
  exact ⟨i, hi, (getElem!_pos p i hi).trans he⟩

end SunDistinctPowers.EightLocal.R78
