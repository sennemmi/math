import EightProductCandidates

namespace SunDistinctPowers.EightLocal

def weightProductsList (m : ℕ) : ℕ → List ℕ
  | 0 => [1]
  | B+1 => ((weightProductsList m B).flatMap fun a =>
      (List.range m).map fun i => (i+1)*a).eraseDups

theorem mem_weightProductsList {m t a : ℕ} :
    a ∈ weightProductsList m t ↔ a ∈ weightProducts m t := by
  induction t generalizing a with
  | zero => simp [weightProductsList,weightProducts]
  | succ t ih =>
    simp only [weightProductsList,List.mem_eraseDups,List.mem_flatMap,List.mem_map,List.mem_range,
      weightProducts,Finset.mem_biUnion,Finset.mem_image,Finset.mem_Icc]
    constructor
    · rintro ⟨u,hu,i,hi,rfl⟩
      exact ⟨u,ih.mp hu,i+1,⟨by omega,by omega⟩,rfl⟩
    · rintro ⟨u,hu,i,hi,rfl⟩
      exact ⟨u,ih.mpr hu,i-1,by omega,by congr 1; omega⟩

def productDifferences (m t : ℕ) : List ℕ :=
  ((weightProductsList m t).flatMap fun a =>
    ((weightProductsList m t).filter fun b => b < a).map fun b => a-b).eraseDups

theorem sub_mem_productDifferences {m t a b : ℕ} (ha : a ∈ weightProducts m t)
    (hb : b ∈ weightProducts m t) (hlt : b < a) : a-b ∈ productDifferences m t := by
  simp only [productDifferences,List.mem_eraseDups,List.mem_flatMap,List.mem_map,List.mem_filter,
    decide_eq_true_eq]
  exact ⟨a,mem_weightProductsList.mpr ha,b,⟨mem_weightProductsList.mpr hb,hlt⟩,rfl⟩

#print axioms mem_weightProductsList
#print axioms sub_mem_productDifferences
end SunDistinctPowers.EightLocal
