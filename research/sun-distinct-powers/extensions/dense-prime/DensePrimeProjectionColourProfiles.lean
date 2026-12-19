import DensePrimeOddPathWiring
import Mathlib.Algebra.Group.Units.Basic

open scoped BigOperators

/-! Exact double-colour constraints for two layers labeled by their
actual projected colours. The path labels are arbitrary injective valid
labels, not a prescribed shift in the diagonal index. -/
namespace DensePrime.ProjectionColourProfiles

open BinaryCarry LiftRealization OddPathWiring

section TwoLayers

variable {A B Q : Type*} [Fintype A] [Fintype B] [DecidableEq A]
  [DecidableEq B] [DecidableEq Q]

/-- A colour can appear at most once in each layer. If it appears in
two distinct triangles, all its occurrences are those two triangles. -/
theorem exact_pair (f : A → Q) (g : B → Q)
    (hf : Function.Injective f) (hg : Function.Injective g)
    {a b : A ⊕ B} (hab : a ≠ b) (he : Sum.elim f g a = Sum.elim f g b) :
    (∀ e : A ⊕ B, Sum.elim f g e = Sum.elim f g a ↔ e = a ∨ e = b) ∧
    (∃ i j, (a = Sum.inl i ∧ b = Sum.inr j) ∨ (a = Sum.inr j ∧ b = Sum.inl i)) := by
  have diff (i : A) (j : B) (hij : f i = g j) :
      ∀ e : A ⊕ B, Sum.elim f g e = f i ↔ e = Sum.inl i ∨ e = Sum.inr j := by
    intro e
    cases e with
    | inl k =>
      constructor
      · exact fun h => Or.inl (congrArg Sum.inl (hf h))
      · rintro (h | h)
        · exact congrArg (Sum.elim f g) h
        · cases h
    | inr k =>
      constructor
      · exact fun h => Or.inr (congrArg Sum.inr (hg (h.trans hij)))
      · rintro (h | h)
        · cases h
        · exact (congrArg (Sum.elim f g) h).trans hij.symm
  cases a with
  | inl i =>
    cases b with
    | inl j => exact (hab (congrArg Sum.inl (hf he))).elim
    | inr j => exact ⟨diff i j he, i, j, Or.inl ⟨rfl,rfl⟩⟩
  | inr j =>
    cases b with
    | inl i =>
      refine ⟨?_, i, j, Or.inr ⟨rfl,rfl⟩⟩
      intro e
      change Sum.elim f g e = g j ↔ e = Sum.inr j ∨ e = Sum.inl i
      have hh : g j=f i := he
      rw [hh,or_comm]
      exact diff i j hh.symm e
    | inr i => exact (hab (congrArg Sum.inr (hg he))).elim

/-- Conversion of a graph-resource demand into the equation on exactly
the two color slots. The resource incidence is an explicit interface. -/
theorem sum_bit_pair {X : Type*} [Fintype X] [DecidableEq X]
    (b : X → Bool) (p : X → Prop) [DecidablePred p]
    {u v : X} (hne : u ≠ v)
    (hp : ∀ x, p x ↔ x = u ∨ x = v)
    (hs : (∑ x, if p x then bitVal (b x) else 0) = 1) :
    bitVal (b u) + bitVal (b v) = 1 := by
  have hfun (x : X) :
      (if p x then bitVal (b x) else 0) =
        (if x=u then bitVal (b u) else 0) + (if x=v then bitVal (b v) else 0) := by
    simp only [hp]
    by_cases h₁ : x=u <;> by_cases h₂ : x=v
    · exact (hne (h₁.symm.trans h₂)).elim
    · simp [h₁,hne]
    · simp [h₂,Ne.symm hne]
    · simp [h₁,h₂]
  simpa only [hfun, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true] using hs

end TwoLayers

section Weighted

variable {h c : Nat} [NeZero h]

def rowBase (v : Fin h → ZMod h) (e : Triangle h c) : Nat :=
  (v (ri e)).val

def colBase (v : Fin h → ZMod h) (slope : (ZMod h)ˣ) (e : Triangle h c) : Nat :=
  ((slope : ZMod h) * v (ci e)).val

def labels (v : Fin h → ZMod h) (μ : (ZMod h)ˣ) (tag : Step h → Fin h) :
    Triangle h c → ZMod h :=
  Sum.elim (fun j : Diag h c => (μ : ZMod h) * v j.val) (fun i => (tag i).val)

private theorem base_cast {x y : Nat} (hx : x<h) (hy : y<h) :
    (base h x y : ZMod h) = (x : ZMod h) + (y : ZMod h) := by
  by_cases he : h ≤ x+y
  · have hn : x+y=(x+y-h)+h := by omega
    have hcast := congrArg (fun z : Nat => (z : ZMod h)) hn
    simpa only [base, if_pos he, Nat.cast_add, ZMod.natCast_self, add_zero] using hcast.symm
  · simp [base, he]

theorem projected_colour (v : Fin h → ZMod h) (slope μ : (ZMod h)ˣ)
    (hμ : (μ : ZMod h) = 1 + (slope : ZMod h))
    (tag : Step h → Fin h)
    (htag : ∀ i, ((tag i).val : ZMod h) =
      v (initial i) + (slope : ZMod h) * v (terminal i))
    (e : Triangle h c) :
    (base h (rowBase v e) (colBase v slope e) : ZMod h) = labels v μ tag e := by
  rw [base_cast (h:=h) (x:=rowBase v e) (y:=colBase v slope e)
    (ZMod.val_lt _) (ZMod.val_lt _)]
  unfold rowBase colBase
  simp only [ZMod.natCast_zmod_val]
  cases e with
  | inl j =>
    change v j.val + (slope : ZMod h) * v j.val = (μ : ZMod h) * v j.val
    rw [hμ, add_mul, one_mul]
  | inr i => exact (htag i).symm

private theorem diag_label_inj (v : Fin h → ZMod h) (μ : (ZMod h)ˣ)
    (hv : Function.Injective v) :
    Function.Injective (fun j : Diag h c => (μ : ZMod h) * v j.val) := by
  intro i j he
  have hh := congrArg (fun z : ZMod h => (↑μ⁻¹ : ZMod h) * z) he
  have hu : (↑μ⁻¹ : ZMod h) * (μ : ZMod h) = 1 := by simp
  simp only [← mul_assoc, hu, one_mul] at hh
  exact Subtype.ext (hv hh)

private theorem step_label_inj (tag : Step h → Fin h) (hi : Function.Injective tag) :
    Function.Injective (fun i => ((tag i).val : ZMod h)) := by
  intro i j hEq
  apply hi
  apply Fin.ext
  have hz := congrArg ZMod.val hEq
  simpa only [ZMod.val_natCast_of_lt (tag i).isLt, ZMod.val_natCast_of_lt (tag j).isLt] using hz

/-- Actual representatives collide only across the two layers, and exactly
one slot from each layer has that colour. The common colour is not either
of the two excluded layer labels. -/
theorem collision_profile (v : Fin h → ZMod h) (slope μ : (ZMod h)ˣ)
    (hμ : (μ : ZMod h) = 1 + (slope : ZMod h)) (hv : Function.Injective v)
    (hc : c<h) (tag : Step h → Fin h) (hi : Function.Injective tag) (miss : Fin h)
    (hmiss : ∀ i, tag i ≠ miss)
    (htag : ∀ i, ((tag i).val : ZMod h) =
      v (initial i) + (slope : ZMod h) * v (terminal i))
    {a b : Triangle h c} (hab : a ≠ b)
    (he : base h (rowBase v a) (colBase v slope a) = base h (rowBase v b) (colBase v slope b)) :
    let z := labels v μ tag a
    z ≠ (μ : ZMod h) * v ⟨c,hc⟩ ∧ z ≠ (miss.val : ZMod h) ∧
    (∀ e, labels v μ tag e = z ↔ e=a ∨ e=b) ∧
    (∃ i j, (a=Sum.inl i ∧ b=Sum.inr j) ∨ (a=Sum.inr j ∧ b=Sum.inl i)) := by
  have hq := congrArg (fun n : Nat => (n : ZMod h)) he
  rw [projected_colour v slope μ hμ tag htag, projected_colour v slope μ hμ tag htag] at hq
  obtain ⟨hp, hs⟩ := exact_pair _ _ (diag_label_inj v μ hv) (step_label_inj tag hi) hab hq
  have hd (j : Diag h c) : (μ : ZMod h) * v j.val ≠ (μ : ZMod h) * v ⟨c,hc⟩ := by
    intro hEq
    have hh := congrArg (fun z : ZMod h => (↑μ⁻¹ : ZMod h) * z) hEq
    have hu : (↑μ⁻¹ : ZMod h) * (μ : ZMod h) = 1 := by simp
    simp only [← mul_assoc, hu, one_mul] at hh
    exact j.property (congrArg Fin.val (hv hh))
  have ht (j : Step h) : ((tag j).val : ZMod h) ≠ (miss.val : ZMod h) := by
    intro hEq
    apply hmiss j
    apply Fin.ext
    have hz := congrArg ZMod.val hEq
    simpa only [ZMod.val_natCast_of_lt (tag j).isLt, ZMod.val_natCast_of_lt miss.isLt] using hz
  refine ⟨?_, ?_, hp, hs⟩
  · obtain ⟨i,j,h | h⟩ := hs
    · rw [h.1]
      exact hd i
    · rw [hq,h.2]
      exact hd i
  · obtain ⟨i,j,h | h⟩ := hs
    · rw [hq,h.2]
      exact ht j
    · rw [h.1]
      exact ht j

/-- Actual-colour resource slot; non-colour slots are kept in a disjoint
summand. The two excluded colours are the free singleton candidates. -/
def slotResource {R : Type*} (other : Triangle h c × Fin 3 → R)
    (label : Triangle h c → ZMod h) (z₁ z₂ : ZMod h) (e : Triangle h c × Fin 3) :
    Option (R ⊕ ZMod h) :=
  if e.2=2 then
    if label e.1=z₁ ∨ label e.1=z₂ then none else some (.inr (label e.1))
  else some (.inl (other e))

theorem slotResource_iff {R : Type*} (other : Triangle h c × Fin 3 → R)
    (label : Triangle h c → ZMod h) (z₁ z₂ z : ZMod h) (hz₁ : z ≠ z₁) (hz₂ : z ≠ z₂)
    (e : Triangle h c × Fin 3) :
    slotResource other label z₁ z₂ e = some (Sum.inr z) ↔
      e.2=2 ∧ label e.1=z := by
  by_cases he : e.2=2
  · by_cases h : label e.1=z₁ ∨ label e.1=z₂
    · have hn : label e.1≠z := fun heq => h.elim
          (fun h₁ => hz₁ (heq.symm.trans h₁)) (fun h₂ => hz₂ (heq.symm.trans h₂))
      simp [slotResource,he,h,hn]
    · simp [slotResource,he,h]
  · simp [slotResource,he]

/-- Adapter to the concrete graph-resource equations. The incidence hypothesis
says precisely how shared actual colours are wired at slot 2; no graph
instantiation or colouring arithmetic is hidden in the demand equation. -/
theorem colour_bits_of_projected_collision {T : Type*} [DecidableEq T]
    (v : Fin h → ZMod h) (slope μ : (ZMod h)ˣ)
    (hμ : (μ : ZMod h) = 1 + (slope : ZMod h)) (hv : Function.Injective v)
    (hc : c<h) (tag : Step h → Fin h) (hi : Function.Injective tag) (miss : Fin h)
    (hmiss : ∀ i, tag i ≠ miss)
    (htag : ∀ i, ((tag i).val : ZMod h) =
      v (initial i) + (slope : ZMod h) * v (terminal i))
    (resource : Triangle h c × Fin 3 → Option T)
    (ofColour : ZMod h → T) (bit : Triangle h c × Fin 3 → Bool)
    (hslot : ∀ z, z ≠ (μ : ZMod h) * v ⟨c,hc⟩ → z ≠ (miss.val : ZMod h) → ∀ e,
      resource e = some (ofColour z) ↔ e.2=2 ∧ labels v μ tag e.1=z)
    (hcount : ∀ z, z ≠ (μ : ZMod h) * v ⟨c,hc⟩ → z ≠ (miss.val : ZMod h) →
      (∑ e, if resource e=some (ofColour z) then bitVal (bit e) else 0)=1)
    {a b : Triangle h c} (hab : a≠b)
    (he : base h (rowBase v a) (colBase v slope a) = base h (rowBase v b) (colBase v slope b)) :
    bitVal (bit (a,2)) + bitVal (bit (b,2)) = 1 := by
  obtain ⟨h1,h2,hp,_⟩ := collision_profile v slope μ hμ hv hc tag hi miss hmiss htag hab he
  let z := labels v μ tag a
  apply sum_bit_pair bit (fun e => resource e=some (ofColour z))
    (u := (a,2)) (v := (b,2)) (fun h => hab (congrArg Prod.fst h))
  · rintro ⟨e,k⟩
    rw [hslot z h1 h2, hp]
    constructor
    · rintro ⟨rfl, rfl | rfl⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (h|h)
      · exact ⟨congrArg Prod.snd h, Or.inl (congrArg Prod.fst h)⟩
      · exact ⟨congrArg Prod.snd h, Or.inr (congrArg Prod.fst h)⟩
  · exact hcount z h1 h2

/-- Fully instantiated shared-colour slot adapter for `slotResource`.
The only remaining premise is the graph assignment's demand at each
constrained colour vertex. -/
theorem slot_bits_of_projected_collision {R : Type*} [DecidableEq R]
    (v : Fin h → ZMod h) (slope μ : (ZMod h)ˣ)
    (hμ : (μ : ZMod h) = 1 + (slope : ZMod h)) (hv : Function.Injective v)
    (hc : c<h) (tag : Step h → Fin h) (hi : Function.Injective tag) (miss : Fin h)
    (hmiss : ∀ i, tag i ≠ miss)
    (htag : ∀ i, ((tag i).val : ZMod h) =
      v (initial i) + (slope : ZMod h) * v (terminal i))
    (other : Triangle h c × Fin 3 → R) (bit : Triangle h c × Fin 3 → Bool)
    (hcount : ∀ z, z ≠ (μ : ZMod h) * v ⟨c,hc⟩ → z ≠ (miss.val : ZMod h) →
      (∑ e, if slotResource other (labels v μ tag) ((μ : ZMod h) * v ⟨c,hc⟩)
        (miss.val : ZMod h) e=some (Sum.inr z) then bitVal (bit e) else 0)=1)
    {a b : Triangle h c} (hab : a≠b)
    (he : base h (rowBase v a) (colBase v slope a) = base h (rowBase v b) (colBase v slope b)) :
    bitVal (bit (a,2)) + bitVal (bit (b,2)) = 1 :=
  colour_bits_of_projected_collision v slope μ hμ hv hc tag hi miss hmiss htag
    (slotResource other (labels v μ tag) ((μ : ZMod h) * v ⟨c,hc⟩) (miss.val : ZMod h))
    Sum.inr bit (fun z hz₁ hz₂ e => slotResource_iff other _ _ _ z hz₁ hz₂ e)
    hcount hab he

end Weighted

#print axioms exact_pair
#print axioms projected_colour
#print axioms collision_profile
#print axioms slotResource_iff
#print axioms colour_bits_of_projected_collision
#print axioms slot_bits_of_projected_collision

end DensePrime.ProjectionColourProfiles
