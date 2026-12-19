import TwoShifts

/-! Integral two-row quota theorem. No assumption on the alphabet. An
overfull row can donate enough differently-coloured elements absent from
the other row, without ever duplicating a column in a row. -/
namespace Sun34.TwoRow
open Finset
variable {I Q : Type*} [Fintype I] [DecidableEq I]

theorem rebalance (U : Finset I) (x : I→Q) (hu : Set.InjOn x U)
    (hv : Set.InjOn x (Uᶜ : Finset I)) (k : ℕ) (low : (Uᶜ : Finset I).card≤k)
    (high : k≤U.card) : ∃ P : Finset I, P.card=k ∧ Set.InjOn x P ∧ Set.InjOn x (Pᶜ : Finset I) := by
  classical
  let V := Uᶜ
  let L := U.image x \ V.image x
  have hL : U.card≤L.card+V.card := by
    simpa [L,card_image_of_injOn hu,card_image_of_injOn hv,V] using
      (card_le_card_sdiff_add_card (s:=U.image x) (t:=V.image x))
  have hK : U.card-k≤L.card := by change V.card≤k at low; omega
  obtain ⟨T,hT,cT⟩ := exists_subset_card_eq hK
  let M := U.filter (fun i => x i∈T)
  have hMU : M ⊆ U := filter_subset _ _
  have im : M.image x=T := by
    ext q
    constructor
    · intro h; obtain ⟨i,hi,rfl⟩ := mem_image.mp h; exact (mem_filter.mp hi).2
    · intro ht; obtain ⟨i,hi,ei⟩ := mem_image.mp (mem_sdiff.mp (hT ht)).1
      exact mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,ei ▸ ht⟩,ei⟩
  have hM : M.card=U.card-k := by rw [←card_image_of_injOn (hu.mono hMU),im,cT]
  have absent (i:I) (hi:i∈M) (j:I) (hj:j∈V) : x i≠x j := by
    intro eq
    exact (mem_sdiff.mp (hT (mem_filter.mp hi).2)).2 (mem_image.mpr ⟨j,hj,eq.symm⟩)
  refine ⟨U\M,by rw [card_sdiff_of_subset hMU,hM]; omega,hu.mono sdiff_subset,?_⟩
  have cases' {i:I} (hi:i∈((U\M)ᶜ:Finset I)) : i∈V ∨ i∈M := by
    by_cases e:i∈U
    · exact Or.inr (by simpa [e] using hi)
    · exact Or.inl (mem_compl.mpr e)
  intro a ha b hb eq
  rcases cases' ha with h|h <;> rcases cases' hb with k|k
  · exact hv h k eq
  · exact (absent b k a h eq.symm).elim
  · exact (absent a h b k eq).elim
  · exact hu (hMU h) (hMU k) eq

#print axioms rebalance
end Sun34.TwoRow