import DensePrimeOddPathWiring
import DensePrimeTwoCutSums

/-! The two individual cut segments each have a colour without a local
partner, provided the zigzag has distinct colours within each layer and
its projected endpoint differences are nonzero. A colour without a
local partner either meets the other segment or is a free output. -/
namespace DensePrime.WeightedCutSums

open DensePrime.OddPathWiring DensePrime.TwoCutSums
open scoped BigOperators

def firstSide {h c : Nat} : Triangle h c → Prop
  | .inl i => i.val.val<c
  | .inr i => i.val<c

def diagonal {R : Type*} [CommRing R] (V : Nat → R) (s : R) (j : Nat) : R :=
  (1+s)*V j

def arrow {R : Type*} [CommRing R] (V : Nat → R) (s : R) (j : Nat) : R :=
  V j+s*V (j+1)

def label {R : Type*} [CommRing R] {h c : Nat} (V : Nat → R) (s : R) : Triangle h c → R
  | .inl i => diagonal V s i.val.val
  | .inr i => arrow V s i.val

def LocalSingleton {α R : Type*} (P : α → Prop) (f : α → R) : Prop :=
  ∃ u, P u ∧ ∀ v, P v → f u=f v → u=v

/-- The imbalance on the segment before the missing diagonal. -/
theorem first_singleton {R : Type*} [CommRing R] {h c : Nat} (hc : c<h)
    (V : Nat → R) (s : R)
    (hD : ∀ ⦃i j⦄, i<h → j<h → diagonal V s i=diagonal V s j → i=j)
    (hA : ∀ ⦃i j⦄, i<h-1 → j<h-1 → arrow V s i=arrow V s j → i=j)
    (hgap : s*(V c-V 0)≠0) :
    LocalSingleton (@firstSide h c) (label V s : Triangle h c → R) := by
  classical
  have hne : (∑ i ∈ Finset.range c, diagonal V s i) ≠ ∑ i ∈ Finset.range c, arrow V s i := by
    intro he
    have hg := left_colour_gap V s c
    change (∑ i ∈ Finset.range c, arrow V s i) - (∑ i ∈ Finset.range c, diagonal V s i) = _ at hg
    rw [he,sub_self] at hg
    exact hgap hg.symm
  have hiD : Set.InjOn (diagonal V s) (↑(Finset.range c) : Set Nat) := by
    intro i hi j hj he
    have hi' := Finset.mem_range.mp (show i ∈ Finset.range c from hi)
    have hj' := Finset.mem_range.mp (show j ∈ Finset.range c from hj)
    exact hD (by omega) (by omega) he
  have hiA : Set.InjOn (arrow V s) (↑(Finset.range c) : Set Nat) := by
    intro i hi j hj he
    have hi' := Finset.mem_range.mp (show i ∈ Finset.range c from hi)
    have hj' := Finset.mem_range.mp (show j ∈ Finset.range c from hj)
    exact hA (by omega) (by omega) he
  rcases colour_without_local_partner (Finset.range c) (Finset.range c) _ _ hiD hiA hne with h | h
  · obtain ⟨i,hi,hw⟩ := h
    have hic := Finset.mem_range.mp hi
    let e : Diag h c := ⟨⟨i,by omega⟩,by change i ≠ c; omega⟩
    refine ⟨.inl e,hic,?_⟩
    intro f hf he
    cases f with
    | inl f =>
      exact congrArg (Sum.inl : Diag h c → Triangle h c)
        (Subtype.ext (Fin.ext (hD e.val.isLt f.val.isLt he)))
    | inr f => exact (hw f.val (Finset.mem_range.mpr hf) he).elim
  · obtain ⟨i,hi,hw⟩ := h
    have hic := Finset.mem_range.mp hi
    let e : Step h := ⟨i,by omega⟩
    refine ⟨.inr e,hic,?_⟩
    intro f hf he
    cases f with
    | inl f => exact (hw f.val.val (Finset.mem_range.mpr hf) he.symm).elim
    | inr f =>
      exact congrArg (Sum.inr : Step h → Triangle h c)
        (Fin.ext (hA e.isLt f.isLt he))

/-- The imbalance on the segment at/after the missing diagonal. -/
theorem second_singleton {R : Type*} [CommRing R] {h c : Nat} (hc : c<h)
    (V : Nat → R) (s : R)
    (hD : ∀ ⦃i j⦄, i<h → j<h → diagonal V s i=diagonal V s j → i=j)
    (hA : ∀ ⦃i j⦄, i<h-1 → j<h-1 → arrow V s i=arrow V s j → i=j)
    (hgap : V c-V (h-1)≠0) :
    LocalSingleton (fun e : Triangle h c => ¬ firstSide e) (label V s) := by
  classical
  let n := h-1-c
  let d := fun i : Nat => diagonal V s (c+i+1)
  let a := fun i : Nat => arrow V s (c+i)
  have hcn : c+n=h-1 := by dsimp [n]; omega
  have hne : (∑ i ∈ Finset.range n, d i) ≠ ∑ i ∈ Finset.range n, a i := by
    intro he
    have hg := right_colour_gap V s c n
    change (∑ i ∈ Finset.range n, a i)-(∑ i ∈ Finset.range n, d i)=_ at hg
    rw [he,sub_self,hcn] at hg
    exact hgap hg.symm
  have hiD : Set.InjOn d (↑(Finset.range n) : Set Nat) := by
    intro i hi j hj he
    have hi' := Finset.mem_range.mp (show i ∈ Finset.range n from hi)
    have hj' := Finset.mem_range.mp (show j ∈ Finset.range n from hj)
    have h := hD (by omega : c+i+1<h) (by omega : c+j+1<h) he
    omega
  have hiA : Set.InjOn a (↑(Finset.range n) : Set Nat) := by
    intro i hi j hj he
    have hi' := Finset.mem_range.mp (show i ∈ Finset.range n from hi)
    have hj' := Finset.mem_range.mp (show j ∈ Finset.range n from hj)
    have h := hA (by omega : c+i<h-1) (by omega : c+j<h-1) he
    omega
  rcases colour_without_local_partner (Finset.range n) (Finset.range n) d a hiD hiA hne with h | h
  · obtain ⟨i,hi,hw⟩ := h
    have hin := Finset.mem_range.mp hi
    let e : Diag h c := ⟨⟨c+i+1,by omega⟩,by change c+i+1 ≠ c; omega⟩
    refine ⟨.inl e,by change ¬ c+i+1<c; omega,?_⟩
    intro f hf he
    cases f with
    | inl f =>
      exact congrArg (Sum.inl : Diag h c → Triangle h c)
        (Subtype.ext (Fin.ext (hD e.val.isLt f.val.isLt he)))
    | inr f =>
      change ¬ f.val<c at hf
      let j := f.val-c
      have hj : j<n := by dsimp [j]; have := f.isLt; omega
      have heq : c+j=f.val := by dsimp [j]; omega
      change d i = arrow V s f.val at he
      have H : d i = a j := by
        change d i = arrow V s (c+j)
        rwa [heq]
      exact (hw j (Finset.mem_range.mpr hj) H).elim
  · obtain ⟨i,hi,hw⟩ := h
    have hin := Finset.mem_range.mp hi
    let e : Step h := ⟨c+i,by omega⟩
    refine ⟨.inr e,by change ¬ c+i<c; omega,?_⟩
    intro f hf he
    cases f with
    | inl f =>
      change ¬ f.val.val<c at hf
      have hprop := f.property
      let j := f.val.val-(c+1)
      have hj : j<n := by dsimp [j]; have := f.val.isLt; omega
      have heq : c+j+1=f.val.val := by dsimp [j]; omega
      change a i = diagonal V s f.val.val at he
      have H : d j = a i := by
        change diagonal V s (c+j+1) = a i
        rw [heq]
        exact he.symm
      exact (hw j (Finset.mem_range.mpr hj) H).elim
    | inr f =>
      exact congrArg (Sum.inr : Step h → Triangle h c)
        (Fin.ext (hA e.isLt f.isLt he))

#print axioms first_singleton
#print axioms second_singleton

end DensePrime.WeightedCutSums
