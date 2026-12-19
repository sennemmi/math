import Mathlib

namespace SunDistinctPowers.EightLocal
open scoped BigOperators

private abbrev Slot := Fin 5
private abbrev Event := Slot × Slot × Slot × Slot

private def attached (e : Event) : Finset (Equiv.Perm Slot) :=
  Finset.univ.filter (fun s => s e.1 = e.2.2.1 ∧ s e.2.1 = e.2.2.2)

private theorem normalizer (i j : Slot) (hij : i ≠ j) :
    ∃ σ : Equiv.Perm Slot, σ 0 = i ∧ σ 1 = j := by
  let π : Equiv.Perm Slot := Equiv.swap 0 i
  have h0 : π 0 = i := Equiv.swap_apply_left _ _
  have h1 : π 1 ≠ i := by
    intro h
    exact (by decide : (1 : Slot) ≠ 0) (π.injective (h.trans h0.symm))
  refine ⟨π.trans (Equiv.swap (π 1) j),?_,?_⟩
  · change Equiv.swap (π 1) j (π 0) = i
    rw [h0, Equiv.swap_apply_of_ne_of_ne h1.symm hij]
  · exact Equiv.swap_apply_left _ _

private theorem attached_card :
    ∀ e : Event, e.1 ≠ e.2.1 → (attached e).card ≤ 6 := by
  intro e h
  rcases e with ⟨i,j,a,b⟩
  change i ≠ j at h
  by_cases hab : a = b
  · have h0 : attached (i,j,a,b) = ∅ := by
      ext σ
      simp only [attached,Finset.mem_filter,Finset.mem_univ,true_and,Finset.notMem_empty,iff_false]
      rintro ⟨h1,h2⟩
      exact h (σ.injective (h1.trans (hab.trans h2.symm)))
    simp [h0]
  · obtain ⟨ρ,hρ0,hρ1⟩ := normalizer i j h
    obtain ⟨τ,hτ0,hτ1⟩ := normalizer a b hab
    have hc : (attached (0,1,0,1)).card = 6 := by decide
    rw [← hc]
    let F (σ : Equiv.Perm Slot) : Equiv.Perm Slot := ρ.trans (σ.trans τ.symm)
    apply Finset.card_le_card_of_injOn F
    · intro σ hσ
      have he := (Finset.mem_filter.mp hσ).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      change (τ.symm (σ (ρ 0)) = 0) ∧ (τ.symm (σ (ρ 1)) = 1)
      change σ i=a ∧ σ j=b at he
      rw [hρ0,hρ1,he.1,he.2,← hτ0,← hτ1]
      exact ⟨τ.symm_apply_apply _,τ.symm_apply_apply _⟩
    · intro σ _ υ _ he
      apply Equiv.ext
      intro k
      have hh := congrArg (fun f : Equiv.Perm Slot => f (ρ.symm k)) he
      apply τ.symm.injective
      simpa only [F,Equiv.trans_apply,Equiv.apply_symm_apply] using hh
private theorem ordered_colpairs_card :
    ((Finset.univ : Finset (Slot × Slot)).filter (fun p => p.1 < p.2)).card = 10 := by
  decide

/-- Joint count for five positions. The ordinary collision events inject
into the ten column pairs; the distinguished events inject into the
five columns. Each can rule out at most 3! permutations. -/
theorem five_union_count {R : Type*} [DecidableEq R]
    (cell : Slot → Slot → R)
    (special : Slot → Slot → Prop) [∀ i j, Decidable (special i j)]
    (hordinary : ∀ {i j k l a b : Slot}, i ≠ j → k ≠ l →
      ¬ special i j → ¬ special k l →
      cell i a = cell j b → cell k a = cell l b → i = k ∧ j = l)
    (tag : Event → Slot)
    (hspecial : ∀ {e f : Event},
      e.1 ≠ e.2.1 → e.2.2.1 < e.2.2.2 → special e.1 e.2.1 →
      cell e.1 e.2.2.1 = cell e.2.1 e.2.2.2 →
      f.1 ≠ f.2.1 → f.2.2.1 < f.2.2.2 → special f.1 f.2.1 →
      cell f.1 f.2.2.1 = cell f.2.1 f.2.2.2 →
      tag e = tag f → e = f) :
    ∃ s : Equiv.Perm Slot, Function.Injective (fun i => cell i (s i)) := by
  classical
  let ok (e : Event) := e.1 ≠ e.2.1 ∧ e.2.2.1 < e.2.2.2 ∧
      cell e.1 e.2.2.1 = cell e.2.1 e.2.2.2
  let A := Finset.univ.filter (fun e => ok e ∧ ¬ special e.1 e.2.1)
  let B := Finset.univ.filter (fun e => ok e ∧ special e.1 e.2.1)
  let T := (Finset.univ : Finset (Slot × Slot)).filter (fun p => p.1 < p.2)
  have hA : A.card ≤ 10 := by
    rw [← ordered_colpairs_card]
    apply Finset.card_le_card_of_injOn (fun e : Event => e.2.2)
    · intro e he
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ((Finset.mem_filter.mp he).2.1).2.1
    · rintro ⟨i,j,a,b⟩ he ⟨k,l,c,d⟩ hf hh
      change (a,b) = (c,d) at hh
      cases hh
      have h₁ := (Finset.mem_filter.mp he).2
      have h₂ := (Finset.mem_filter.mp hf).2
      obtain ⟨rfl,rfl⟩ := hordinary h₁.1.1 h₂.1.1 h₁.2 h₂.2 h₁.1.2.2 h₂.1.2.2
      rfl
  have hB : B.card ≤ 5 := by
    have hc : (Finset.univ : Finset Slot).card = 5 := by simp [Slot]
    rw [← hc]
    apply Finset.card_le_card_of_injOn tag
    · intro e he
      exact Finset.mem_univ _
    · intro e he f hf ht
      have h₁ := (Finset.mem_filter.mp he).2
      have h₂ := (Finset.mem_filter.mp hf).2
      exact hspecial h₁.1.1 h₁.1.2.1 h₁.2 h₁.1.2.2 h₂.1.1 h₂.1.2.1 h₂.2 h₂.1.2.2 ht
  let E := A ∪ B
  let bad := E.biUnion attached
  have hE : E.card ≤ 15 := (Finset.card_union_le A B).trans (by omega)
  have hBnd : bad.card ≤ 90 := by
    calc
      bad.card ≤ ∑ e ∈ E, (attached e).card := Finset.card_biUnion_le
      _ ≤ ∑ _ ∈ E, (6 : ℕ) := by
        apply Finset.sum_le_sum
        intro e he
        apply attached_card
        rcases Finset.mem_union.mp he with h | h
        · exact (Finset.mem_filter.mp h).2.1.1
        · exact (Finset.mem_filter.mp h).2.1.1
      _ ≤ 90 := by simp; omega
  by_contra! h
  have hAll : (Finset.univ : Finset (Equiv.Perm Slot)) ⊆ bad := by
    intro s _
    have hs := h s
    simp only [Function.Injective] at hs
    push Not at hs
    obtain ⟨i,j,hc,hij⟩ := hs
    have hj : s i ≠ s j := fun hj => hij (s.injective hj)
    have addBad {i j : Slot} (hij : i ≠ j) (hlt : s i < s j)
        (hc : cell i (s i) = cell j (s j)) : s ∈ bad := by
      apply Finset.mem_biUnion.mpr
      let e : Event := (i,j,s i,s j)
      refine ⟨e,?_,?_⟩
      · apply Finset.mem_union.mpr
        by_cases hx : special i j
        · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨hij,hlt,hc⟩,hx⟩)
        · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨hij,hlt,hc⟩,hx⟩)
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl,rfl⟩
    rcases lt_or_gt_of_ne hj with hm|hm
    · exact addBad hij hm hc
    · exact addBad hij.symm hm hc.symm
  have hb := (Finset.card_le_card hAll).trans hBnd
  rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin] at hb
  norm_num at hb

#print axioms five_union_count
end SunDistinctPowers.EightLocal
