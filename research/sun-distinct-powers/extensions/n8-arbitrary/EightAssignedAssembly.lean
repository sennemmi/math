import AsymptoticSun

namespace SunDistinctPowers.EightLocal

/-- Turn bijective weight-slot allocation plus classwise permutations
and cross-class separation into one global distinct-powers witness.
Weights are not required to form contiguous intervals in a class. -/
theorem assemble_on_assigned_slots {G K : Type*} [Group G] {n : ℕ}
    (width : K → ℕ) (label slot : (Σ k : K, Fin (width k)) ≃ Fin n)
    (a : Fin n → G)
    (hlocal : ∀ k, ∃ σ : Equiv.Perm (Fin (width k)),
      Function.Injective (fun i => a (label ⟨k,σ i⟩) ^ ((slot ⟨k,i⟩).val+1)))
    (sep : ∀ k l (i i' : Fin (width k)) (j j' : Fin (width l)), k ≠ l →
      a (label ⟨k,i'⟩) ^ ((slot ⟨k,i⟩).val+1) ≠
      a (label ⟨l,j'⟩) ^ ((slot ⟨l,j⟩).val+1)) :
    ∃ σ : Equiv.Perm (Fin n), Function.Injective (fun i => a (σ i)^(i.val+1)) := by
  classical
  choose σ hσ using hlocal
  let P : Equiv.Perm (Σ k : K, Fin (width k)) := Equiv.sigmaCongrRight σ
  let out (z : Σ k : K, Fin (width k)) :=
    a (label (P z)) ^ ((slot z).val+1)
  have hout : Function.Injective out := by
    apply SunDistinctPowers.sigma_injective_of_sections out
    · rintro ⟨k,i⟩ ⟨l,j⟩ h
      by_contra hne
      exact sep k l i (σ k i) j (σ l j) hne h
    · intro k
      exact hσ k
  let π := slot.symm.trans (P.trans label)
  refine ⟨π,?_⟩
  intro i j h
  apply slot.symm.injective
  apply hout
  simpa only [out,π,Equiv.trans_apply,Equiv.apply_symm_apply] using h

#print axioms assemble_on_assigned_slots
end SunDistinctPowers.EightLocal
