import SixMixedSeedTransfer

namespace SunDistinctPowers.EightLocal.SeedChecker

def simpleSeedsPair (m d k : ℕ) (p : ℕ × ℕ) : List (List ℕ) :=
  (((factorLists m k p.1).flatMap fun a =>
    (factorLists m k p.2).filterMap fun b =>
      let s := normalizedVertices m d a b
      if s.Nodup then some (s.foldr insertSeed []) else none)).eraseDups

theorem all_simple_seed_exists_pair {m d k : ℕ} {s : List ℕ}
    (hs : s ∈ allSimpleSeeds m d k) :
    ∃ p ∈ productPairs m d k, s ∈ simpleSeedsPair m d k p := by
  obtain ⟨⟨a,b⟩,hab,hf⟩ := List.mem_filterMap.mp (List.mem_eraseDups.mp hs)
  obtain ⟨p,hp,hh⟩ := List.mem_flatMap.mp hab
  obtain ⟨a',ha,hh'⟩ := List.mem_flatMap.mp hh
  obtain ⟨b',hb,he⟩ := List.mem_map.mp hh'
  cases he
  exact ⟨p,hp,List.mem_eraseDups.mpr
    (List.mem_flatMap.mpr ⟨a,ha,List.mem_filterMap.mpr ⟨b,hb,hf⟩⟩)⟩

theorem certificate_of_pair_checks {m d k : ℕ} {R : List ℕ} {B : ℕ}
    (bound : ∀ p ∈ productPairs m d k, ∀ s ∈ simpleSeedsPair m d k p,
       seedBudgetBag m d R s < B) :
    ∀ s ∈ allSimpleSeeds m d k, seedBudgetBag m d R s < B := by
  intro s hs
  obtain ⟨p,hp,h⟩ := all_simple_seed_exists_pair hs
  exact bound p hp s h

#print axioms certificate_of_pair_checks
end SunDistinctPowers.EightLocal.SeedChecker