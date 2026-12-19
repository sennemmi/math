import EightSeedShardCertificate

namespace SunDistinctPowers.EightLocal.SeedChecker

def simpleSeedsPairHead (m d k : ℕ) (p : ℕ × ℕ) (h : ℕ) : List (List ℕ) :=
  ((((factorLists m k p.1).filter fun a => a.headD 0 = h).flatMap fun a =>
    (factorLists m k p.2).filterMap fun b =>
      let s := normalizedVertices m d a b
      if s.Nodup then some (s.foldr insertSeed []) else none)).eraseDups

theorem simple_seed_exists_head {m d k : ℕ} (p : ℕ × ℕ) {s : List ℕ}
    (hs : s ∈ simpleSeedsPair m d (k+1) p) :
    ∃ h ∈ List.range' 1 m, s ∈ simpleSeedsPairHead m d (k+1) p h := by
  obtain ⟨a,ha,hh⟩ := List.mem_flatMap.mp (List.mem_eraseDups.mp hs)
  have haHead : a.headD 0 ∈ List.range' 1 m := by
    simp only [factorLists,List.mem_flatMap] at ha
    obtain ⟨i,hi,ha'⟩ := ha
    split at ha'
    · obtain ⟨b,_,rfl⟩ := List.mem_map.mp ha'
      exact hi
    · exact (List.not_mem_nil ha').elim
  refine ⟨a.headD 0,haHead,?_⟩
  apply List.mem_eraseDups.mpr
  exact List.mem_flatMap.mpr ⟨a,List.mem_filter.mpr ⟨ha,by simp⟩,hh⟩

#print axioms simple_seed_exists_head
end SunDistinctPowers.EightLocal.SeedChecker