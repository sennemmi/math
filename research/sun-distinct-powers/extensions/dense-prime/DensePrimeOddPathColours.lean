import DensePrimeOddPathWiring
import Mathlib.Tactic.LinearCombination

open scoped BigOperators

/-! Actual projected colours of the odd unit-step path and exact
two-slot colour demands. No connectivity hypothesis is hidden here. -/
namespace DensePrime.OddPathColours

open DensePrime.OddUnitPath DensePrime.OddPathWiring
open DensePrime.BinaryCarry DensePrime.LiftRealization

private theorem twice_half {h : Nat} (hh : h%2=1) :
    2*(half h : ZMod h)=1 := by
  have hn : 2*half h=h+1 := by dsimp [half]; omega
  have hcast := congrArg (fun z : Nat => (z:ZMod h)) hn
  simpa only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add,Nat.cast_one,ZMod.natCast_self,zero_add] using hcast

private theorem cast_mod {h n : Nat} : ((n%h:Nat):ZMod h)=n := by
  have hn := congrArg (fun j : Nat => (j:ZMod h)) (Nat.mod_add_div n h)
  simpa only [Nat.cast_add,Nat.cast_mul,ZMod.natCast_self,zero_mul,mul_zero,add_zero] using hn

private theorem alt_base {h x y : Nat} (hx : x<h) (hy : y<h) :
    (base h x y : ZMod h)=(x:ZMod h)+(y:ZMod h) := by
  by_cases he : h ≤ x+y
  · have hn : x+y=(x+y-h)+h := by omega
    have hcast := congrArg (fun z : Nat => (z:ZMod h)) hn
    simpa only [base,if_pos he,Nat.cast_add,ZMod.natCast_self,add_zero] using hcast.symm
  · simp [base,he]

def rowBase {h c : Nat} (d : ZMod h) (u : (ZMod h)ˣ) (e : Triangle h c) : Nat :=
  (V d u (ri e).val).val
def colBase {h c : Nat} (d : ZMod h) (u : (ZMod h)ˣ) (e : Triangle h c) : Nat :=
  (V d u (ci e).val).val

theorem projected_colour {h c : Nat} [NeZero h] (hh : h%2=1)
    (d : ZMod h) (u : (ZMod h)ˣ) (e : Triangle h c) :
    (base h (rowBase d u e) (colBase d u e) : ZMod h) =
      V d u (zi e).val+V d u (zi e).val := by
  rw [alt_base (h:=h) (x:=rowBase d u e) (y:=colBase d u e) (ZMod.val_lt _) (ZMod.val_lt _)]
  unfold rowBase colBase
  simp only [ZMod.natCast_zmod_val]
  cases e with
  | inl i => rfl
  | inr i =>
    change V d u i.val + V d u (i.val+1) =
      V d u ((i.val+half h)%h) + V d u ((i.val+half h)%h)
    unfold V
    simp only [cast_mod,Nat.cast_add,Nat.cast_one]
    linear_combination -(u:ZMod h) * twice_half hh

private theorem tag_injective {h : Nat} : Function.Injective (tag (h:=h)) := by
  intro i j he
  have hz : (i.val+half h)%h=(j.val+half h)%h := congrArg Fin.val he
  have hz' : (half h+i.val)%h=(half h+j.val)%h := by simpa only [Nat.add_comm] using hz
  have hc : Nat.ModEq h i.val j.val := Nat.ModEq.add_left_cancel' (half h) hz'
  have hi := i.isLt
  have hj := j.isLt
  change i.val%h=j.val%h at hc
  exact Fin.ext (by simpa [Nat.mod_eq_of_lt (by omega : i.val<h),
    Nat.mod_eq_of_lt (by omega : j.val<h)] using hc)

private theorem shared_slot_iff {h c : Nat} (e : Triangle h c × Fin 3) (j : Shared h c) :
    resource e=some (colour j) ↔ e.2=2 ∧ zi e.1=j.val := by
  rcases e with ⟨e,s⟩
  have hcases : s=0 ∨ s=1 ∨ s=2 := (by decide : ∀ s : Fin 3, s=0 ∨ s=1 ∨ s=2) s
  rcases hcases with rfl | rfl | rfl
  · simp [resource_row, row, colour]
  · simp [resource_col, col, colour]
  · by_cases hj : (zi e).val≠c ∧ (zi e).val≠miss h
    · rw [resource_colour e hj]
      constructor
      · intro he
        have hT := Option.some.inj he
        have ht : (⟨zi e,hj⟩ : Shared h c) = j := Sum.inr.inj (Sum.inr.inj hT)
        exact ⟨rfl,congrArg Subtype.val ht⟩
      · rintro ⟨_,he⟩
        exact congrArg (fun t : Shared h c => some (colour t)) (Subtype.ext he)
    · have he : (zi e).val=c ∨ (zi e).val=miss h := by
        by_cases hn : (zi e).val=c
        · exact Or.inl hn
        · exact Or.inr (by by_contra! ht; exact hj ⟨hn,ht⟩)
      rw [resource_free e he]
      constructor
      · intro h; cases h
      · rintro ⟨_,heq⟩
        exact (hj (heq.symm ▸ j.property)).elim

/-- If two distinct triangles have the same projected colour, their slots
are exactly the two occurrences of one constrained colour resource. -/
theorem colour_bits_of_projected_collision {h c : Nat} [NeZero h] (hh : h%2=1)
    (d : ZMod h) (u : (ZMod h)ˣ) (bit : Triangle h c × Fin 3 → Bool)
    (hcount : ∀ j : Shared h c,
      (∑ e, if resource e=some (colour j) then bitVal (bit e) else 0)=1)
    {a b : Triangle h c} (hab : a≠b)
    (he : base h (rowBase d u a) (colBase d u a) =
        base h (rowBase d u b) (colBase d u b)) :
    bitVal (bit (a,2)) + bitVal (bit (b,2)) = 1 := by
  have hp := congrArg (fun n : Nat => (n:ZMod h)) he
  rw [projected_colour hh, projected_colour hh] at hp
  have htag := (projected_colours hh d u).1 hp
  have finish (i : Diag h c) (j : Step h) (ht : i.val=tag j) :
      bitVal (bit (.inl i,2)) + bitVal (bit (.inr j,2))=1 := by
    let z : Shared h c := ⟨i.val,i.property,by rw [ht]; exact tag_ne_missing hh j⟩
    let d₁ : Triangle h c × Fin 3 := (.inl i,2)
    let d₂ : Triangle h c × Fin 3 := (.inr j,2)
    have hne : d₁≠d₂ := by simp [d₁,d₂]
    have hf (e : Triangle h c × Fin 3) :
        resource e=some (colour z) ↔ e=d₁ ∨ e=d₂ := by
      rcases e with ⟨e,k⟩
      rw [shared_slot_iff]
      cases e with
      | inl l =>
        change k=2 ∧ l.val=i.val ↔ (.inl l,k)=d₁ ∨ (.inl l,k)=d₂
        constructor
        · rintro ⟨rfl,he⟩
          exact Or.inl (congrArg (fun x : Diag h c => ((Sum.inl x : Triangle h c),(2:Fin 3))) (Subtype.ext he))
        · rintro (he|he)
          · exact ⟨congrArg Prod.snd he,congrArg (fun x : Diag h c => x.val)
                (Sum.inl.inj (congrArg Prod.fst he))⟩
          · exact False.elim (by cases (congrArg Prod.fst he))
      | inr l =>
        change k=2 ∧ tag l=i.val ↔ (.inr l,k)=d₁ ∨ (.inr l,k)=d₂
        constructor
        · rintro ⟨rfl,he⟩
          exact Or.inr (congrArg (fun x : Step h => ((Sum.inr x : Triangle h c),(2:Fin 3)))
            (tag_injective (he.trans ht)))
        · rintro (he|he)
          · exact False.elim (by cases (congrArg Prod.fst he))
          · exact ⟨congrArg Prod.snd he,
              (congrArg tag (Sum.inr.inj (congrArg Prod.fst he))).trans ht.symm⟩
    have hfun (e : Triangle h c × Fin 3) :
        (if resource e=some (colour z) then bitVal (bit e) else 0) =
          (if e=d₁ then bitVal (bit d₁) else 0) +
          (if e=d₂ then bitVal (bit d₂) else 0) := by
      simp only [hf e]
      by_cases h₁ : e=d₁ <;> by_cases h₂ : e=d₂
      · exact (hne (h₁.symm.trans h₂)).elim
      · simp [h₁,hne]
      · simp [h₂,Ne.symm hne]
      · simp [h₁,h₂]
    simpa only [hfun,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true] using hcount z
  cases a with
  | inl i =>
    cases b with
    | inl j => exact (hab (congrArg Sum.inl (Subtype.ext htag))).elim
    | inr j => exact finish i j htag
  | inr i =>
    cases b with
    | inl j => rw [add_comm]; exact finish j i htag.symm
    | inr j => exact (hab (congrArg Sum.inr (tag_injective htag))).elim

#print axioms projected_colour
#print axioms colour_bits_of_projected_collision

end DensePrime.OddPathColours
