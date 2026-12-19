import DensePrimePathPhases

/-! The path slot construction also works when its cut is exactly a
terminal vertex: on that side the two omitted high bits are complementary. -/
namespace DensePrime.PathSlots

open DensePrime.BinaryCarry

private theorem step_ne_end {h : Nat} (col : Bool) (j : Step h) :
    j.val + offset col ≠ endHole h col := by
  have hj := j.property
  cases col <;> simp [offset,endHole] <;> omega

private theorem exists_step {h i : Nat} (col : Bool) (hi : i < h)
    (hn : i ≠ endHole h col) : ∃ j : Step h, j.val + offset col = i := by
  cases col
  · have hj : i + 1 < h := by simp [endHole] at hn; omega
    exact ⟨⟨i,hj⟩, by simp [offset]⟩
  · have hi₀ : i ≠ 0 := by simpa [endHole] using hn
    refine ⟨⟨i-1, by omega⟩, ?_⟩
    simp [offset]
    omega

theorem slots_onto_boundary {h c i : Nat}
    (col cutBit : Bool) (phase : Nat → Bool) (b : Bool) (hi : i < h)
    (hcompat : c = endHole h col → cutBit = phase c)
    (hm : mask h c col cutBit phase i b) :
    ∃ e : Edge h c, index col e = i ∧ bit col cutBit phase e = b := by
  by_cases hic : i = c
  · subst i
    have hn : c ≠ endHole h col := by
      intro he
      have hc := (hm.1 rfl).symm.trans (hm.2 he)
      rw [hcompat he] at hc
      cases hp : phase c <;> simp [hp] at hc
    obtain ⟨j,hj⟩ := exists_step col hi hn
    exact ⟨.inr j, hj, by simp [bit,hj,(hm.1 rfl).symm]⟩
  · by_cases he : i = endHole h col
    · exact ⟨.inl ⟨i, hi, hic⟩, rfl, (hm.2 he).symm⟩
    · by_cases hb : b = !phase i
      · exact ⟨.inl ⟨i,hi,hic⟩,rfl,hb.symm⟩
      · have hbp : b = phase i := by
          cases h : phase i <;> cases b <;> simp_all
        obtain ⟨j,hj⟩ := exists_step col hi he
        exact ⟨.inr j,hj,by simp [bit,hj,hic,hbp]⟩

private theorem eq_of_avoids_not (a b : Bool) (hab : a ≠ !b) : a=b := by
  cases a <;> cases b <;> simp_all

private theorem eq_not_of_avoids (a b : Bool) (hab : a ≠ b) : a = !b := by
  cases a <;> cases b <;> simp_all

theorem encoded_range_boundary {h c : Nat} (hpos : 0 < h) (hhc : c < h) (V : Nat → Nat)
    (s b : Bool) (p : Nat → Bool) (hcompat : c = endHole h s → b = p c)
    (hv : ∀ i, i<h → V i<h)
    (hinj : ∀ {i j}, i<h → j<h → V i=V j → i=j)
    (honto : ∀ a, a<h → ∃ i, i<h ∧ V i=a) (x : Nat) :
    (x<2*h ∧ x≠encode h (V c) (!b) ∧ x≠encode h (V (endHole h s)) (p (endHole h s))) ↔
    ∃ e : Edge h c, encoded V s b p e = x := by
  have hhe : endHole h s < h := by cases s <;> simp [endHole] <;> omega
  constructor
  · rintro ⟨hx,hxc,hxe⟩
    obtain ⟨u,bx,hu,he⟩ := encode_surj hx
    obtain ⟨i,hi,hVi⟩ := honto u hu
    have hm : mask h c s b p i bx := by
      constructor
      · intro h
        have hne : bx ≠ !b := by
          intro heq
          apply hxc
          rw [← he, ← hVi,h,heq]
        exact eq_of_avoids_not _ _ hne
      · intro h
        have hne : bx ≠ p i := by
          intro heq
          apply hxe
          rw [← he, ← hVi,heq,h]
        exact eq_not_of_avoids _ _ hne
    obtain ⟨e,hei,heb⟩ := slots_onto_boundary s b p bx hi hcompat hm
    exact ⟨e,by simpa only [encoded,hei,heb,hVi] using he⟩
  · rintro ⟨e,rfl⟩
    have hi := index_lt s e
    have hm := holds_mask s b p e
    refine ⟨encode_lt (hv _ hi) _,?_,?_⟩
    · intro he
      obtain ⟨hu,hb⟩ := encode_inj (hv _ hi) (hv _ hhc) he
      have heq := hinj hi hhc hu
      have hc' := (hm.1 heq).symm.trans hb
      cases b <;> simp at hc'
    · intro he
      obtain ⟨hu,hb⟩ := encode_inj (hv _ hi) (hv _ hhe) he
      have heq := hinj hi hhe hu
      have hbit := (hm.2 heq).symm.trans hb
      rw [heq] at hbit
      cases h : p (endHole h s) <;> simp [h] at hbit

#print axioms slots_onto_boundary
#print axioms encoded_range_boundary

end DensePrime.PathSlots
