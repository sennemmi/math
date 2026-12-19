import EightSeedFrequency

namespace SunDistinctPowers.EightLocal.SeedChecker

theorem insertSeed_perm (a : ℕ) (l : List ℕ) : (insertSeed a l).Perm (a::l) := by
  induction l with
  | nil => exact .refl _
  | cons b l ih =>
    unfold insertSeed
    split
    · exact .refl _
    · exact (ih.cons b).trans (List.Perm.swap a b l)

theorem sortedSeed_perm (l : List ℕ) : (l.foldr insertSeed []).Perm l := by
  induction l with
  | nil => exact .refl _
  | cons a l ih =>
    exact (insertSeed_perm a _).trans (ih.cons a)

theorem mem_shortlistSeeds {m d k : ℕ} {a b : List ℕ}
    (h : (a,b) ∈ labelPairs m d k)
    (hn : (normalizedVertices m d a b).Nodup)
    (hc : chordless m d (normalizedVertices m d a b) = true) :
    (normalizedVertices m d a b).foldr insertSeed [] ∈ shortlistSeeds m d k := by
  unfold shortlistSeeds
  rw [List.mem_eraseDups]
  apply List.mem_filterMap.mpr
  exact ⟨(a,b),h,by simp [hn,hc]⟩

#print axioms sortedSeed_perm
#print axioms mem_shortlistSeeds
end SunDistinctPowers.EightLocal.SeedChecker