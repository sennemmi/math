import EightMultisetChecker

namespace SunDistinctPowers.EightLocal

/-- Independent small kernel obligations for fixed first and second
tail entries. This avoids monolithic verification of the complete
six-element multiset table at once. -/
theorem six_check_of_two_prefixes {p : ℕ}
    (h : ∀ a b : Fin p, 1 ≤ a.val → a ≤ b →
      checkTails p 3 b.val [b.val,a.val,1] (normalizedMatchingCheck 6 p) = true) :
    checkTails p 5 1 [1] (normalizedMatchingCheck 6 p) = true := by
  change (List.range' 1 (p-1)).all (fun a =>
    (List.range' a (p-a)).all (fun b =>
      checkTails p 3 b [b,a,1] (normalizedMatchingCheck 6 p))) = true
  apply List.all_eq_true.mpr
  intro a ha
  apply List.all_eq_true.mpr
  intro b hb
  obtain ⟨i,hi,rfl⟩ := List.mem_range'.mp ha
  obtain ⟨j,hj,rfl⟩ := List.mem_range'.mp hb
  simp only [one_mul,mul_one] at *
  exact h ⟨1+i,by omega⟩ ⟨1+i+j,by omega⟩ (by change 1 ≤ 1+i; omega) (by change 1+i ≤ 1+i+j; omega)

#print axioms six_check_of_two_prefixes
end SunDistinctPowers.EightLocal
