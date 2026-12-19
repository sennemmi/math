import SunDistinctPowers

namespace SunDistinctPowers.EightLocal

/-- The numerical step in a rational-potential component. -/
theorem ordered_products {n : ℕ} (w x : Fin n → ℚ) (hw : StrictMono w)
    (hx : StrictMono x) (hw₀ : ∀ i, 0 < w i) (hx₀ : ∀ i, 0 < x i) :
    Function.Injective (fun i => w i * x i) := by
  apply StrictMono.injective
  intro i j hij
  exact mul_lt_mul_of_pos_left (hx hij) (hw₀ i) |>.trans
    (mul_lt_mul_of_pos_right (hw hij) (hx₀ j))

/-- In three rows, two assigned columns determine the permutation. -/
private theorem triple_perm_unique (s t : Equiv.Perm (Fin 3)) {a b : Fin 3}
    (hab : a ≠ b) (ha : s a = t a) (hb : s b = t b) : s = t := by
  apply Equiv.ext
  intro k
  by_cases hka : k = a
  · simpa [hka] using ha
  by_cases hkb : k = b
  · simpa [hkb] using hb
  obtain ⟨i, hi⟩ := t.surjective (s k)
  have hia : i ≠ a := by
    intro h
    subst i
    exact hka (s.injective (hi.symm.trans ha.symm))
  have hib : i ≠ b := by
    intro h
    subst i
    exact hkb (s.injective (hi.symm.trans hb.symm))
  have hik : i = k := by
    by_contra h
    fin_cases a <;> fin_cases b <;> fin_cases k <;> fin_cases i <;> contradiction
  simpa [hik] using hi.symm

/-- An ordered pair of columns can spoil at most one permutation if
its two collision rows are uniquely determined. -/
theorem triple_collision_count {R : Type*} (cell : Fin 3 → Fin 3 → R)
    (uniqueRows : ∀ {a b i j k l : Fin 3}, a ≠ b → i ≠ j → k ≠ l →
      cell i a = cell j b → cell k a = cell l b → i = k ∧ j = l) :
    ∃ s : Equiv.Perm (Fin 3), Function.Injective (fun i => cell i (s i)) := by
  classical
  by_contra! h
  have bad (s : Equiv.Perm (Fin 3)) :
      ∃ a b : Fin 3, a < b ∧ cell (s.symm a) a = cell (s.symm b) b := by
    have hn := h s
    simp only [Function.Injective] at hn
    push Not at hn
    obtain ⟨i,j,hij,hnij⟩ := hn
    have hs : s i ≠ s j := fun he => hnij (s.injective he)
    rcases lt_or_gt_of_ne hs with hl|hr
    · exact ⟨s i,s j,hl,by simpa using hij⟩
    · exact ⟨s j,s i,hr,by simpa using hij.symm⟩
  choose a b hab hc using bad
  let f (s : Equiv.Perm (Fin 3)) : {p : Fin 3 × Fin 3 // p.1 < p.2} :=
    ⟨(a s,b s),hab s⟩
  have hf : Function.Injective f := by
    intro s t he
    have he' := congrArg Subtype.val he
    have ha' : a s = a t := congrArg Prod.fst he'
    have hb' : b s = b t := congrArg Prod.snd he'
    have ht := hc t
    rw [←ha',←hb'] at ht
    have hne : a s ≠ b s := ne_of_lt (hab s)
    obtain ⟨hi,hj⟩ := uniqueRows hne
      (fun hh => hne (s.symm.injective hh)) (fun hh => hne (t.symm.injective hh)) (hc s) ht
    have hs := triple_perm_unique s.symm t.symm hne hi hj
    simpa using congrArg Equiv.symm hs
  have hle := Fintype.card_le_of_injective f hf
  rw [Fintype.card_perm, Fintype.card_fin] at hle
  have hcard : Fintype.card {p : Fin 3 × Fin 3 // p.1 < p.2} = 3 := by decide
  rw [hcard] at hle
  norm_num at hle

#print axioms ordered_products
#print axioms triple_collision_count
end SunDistinctPowers.EightLocal
