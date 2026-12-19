import DensePrimeCutBackbone
import DensePrimeWeightedCutSums

/-! Open incidence graph for a weighted, two-layer path. The only
remaining combinatorial inputs are a shared-colour coverage witness
and the two local singletons supplied by the exact cut sums. -/
namespace DensePrime.WeightedWiring

open IncidenceParity TriangleIncidence OddPathWiring WeightedCutSums CutBackbone

abbrev Shared {Z : Type*} (u v : Z) := {z : Z // z≠u ∧ z≠v}
abbrev Resource {Z : Type*} (h : Nat) (u v : Z) := Fin h ⊕ (Fin h ⊕ Shared u v)
abbrev Vertex {Z : Type*} (h c : Nat) (u v : Z) := Option (Triangle h c ⊕ Resource h u v)

def slot {h c : Nat} {Z : Type*} [DecidableEq Z]
    (label : Triangle h c → Z) (u v : Z) (e : Triangle h c × Fin 3) : Option (Resource h u v) :=
  if e.2=0 then some (.inl (ri e.1)) else
  if e.2=1 then some (.inr (.inl (ci e.1))) else
  if H : label e.1≠u ∧ label e.1≠v then some (.inr (.inr ⟨label e.1,H⟩)) else none

abbrev Goes {h c : Nat} {Z : Type*} [DecidableEq Z]
    (label : Triangle h c → Z) (u v : Z) (a b : Vertex h c u v) :=
  Reach left (right (slot label u v)) a b

/-- If each segment has an unmatched-in-that-segment colour, and all
nonfree colours have a second occurrence, all resource vertices connect
to the common free root. No bound on the path step or order is needed. -/
theorem connected {h c : Nat} {Z : Type*} [DecidableEq Z]
    (hc : c<h) (label : Triangle h c → Z) (u v : Z)
    (hcover : ∀ z : Shared u v, ∃ e, label e=z.val)
    (hpair : ∀ e, label e≠u → label e≠v → ∃ f, e≠f ∧ label e=label f)
    (hfree : ∃ e, label e=u ∨ label e=v)
    (leftSingle : LocalSingleton (@firstSide h c) label)
    (rightSingle : LocalSingleton (fun e : Triangle h c => ¬ firstSide e) label) :
    ∀ a : Vertex h c u v, Goes label u v a none := by
  let T : Triangle h c → Vertex h c u v := fun e => some (.inl e)
  let C : Fin h → Vertex h c u v := fun j => some (.inr (.inr (.inl j)))
  let R : Fin h → Vertex h c u v := fun j => some (.inr (.inl j))
  let K : Shared u v → Vertex h c u v := fun j => some (.inr (.inr (.inr j)))
  let L := colAnchor C hc
  let U := rowAnchor R hc
  have trow (e : Triangle h c) : Goes label u v (T e) (R (ri e)) := by
    have H : Goes label u v (T e) ((slot label u v (e,0)).map Sum.inr) := Reach.edge (e,0)
    simpa [left,right,T,R,slot] using H
  have tcol (e : Triangle h c) : Goes label u v (T e) (C (ci e)) := by
    have H : Goes label u v (T e) ((slot label u v (e,1)).map Sum.inr) := Reach.edge (e,1)
    simpa [left,right,T,C,slot,show (1:Fin 3)≠0 by decide] using H
  have tcolour (e : Triangle h c) (he : label e≠u ∧ label e≠v) :
      Goes label u v (T e) (K ⟨label e,he⟩) := by
    have H : Goes label u v (T e) ((slot label u v (e,2)).map Sum.inr) := Reach.edge (e,2)
    simpa [left,right,T,K,slot,he,show (2:Fin 3)≠0 by decide,show (2:Fin 3)≠1 by decide] using H
  have tfree (e : Triangle h c) (he : label e=u ∨ label e=v) : Goes label u v (T e) none := by
    have hn : ¬ (label e≠u ∧ label e≠v) := fun hh => he.elim hh.1 hh.2
    have H : Goes label u v (T e) ((slot label u v (e,2)).map Sum.inr) := Reach.edge (e,2)
    simpa [left,right,T,slot,hn,show (2:Fin 3)≠0 by decide,show (2:Fin 3)≠1 by decide] using H
  have tHop {e f : Triangle h c} (he : label e≠u ∧ label e≠v) (heq : label e=label f) :
      Goes label u v (T e) (T f) := by
    have hu : label f≠u ∧ label f≠v := heq ▸ he
    have hp : (⟨label e,he⟩ : Shared u v) = ⟨label f,hu⟩ := Subtype.ext heq
    exact .join (tcolour e he) (walk_reverse (by rw [hp]; exact tcolour f hu))
  have transportDiag (j : Fin h) (hj : j.val ≠ c) : Goes label u v (C j) (R j) := by
    let e : Triangle h c := .inl ⟨j, hj⟩
    exact .join (walk_reverse (tcol e)) (trow e)
  have transportStep (j k : Fin h) (hk : k.val=j.val+1) : Goes label u v (R j) (C k) := by
    let i : Step h := ⟨j.val, by have := k.isLt; omega⟩
    let e : Triangle h c := .inr i
    have hj' : ri e = j := Fin.ext rfl
    have hk' : ci e = k := Fin.ext hk.symm
    simpa only [hj', hk'] using Reach.join (walk_reverse (trow e)) (tcol e)
  let s := segments C R hc transportDiag transportStep
  have leftTri (e : Triangle h c) (he : firstSide e) : Goes label u v (T e) L := by
    have he' : (ri e).val<c := by cases e <;> exact he
    exact .join (trow e) (s.rowLeft (ri e) he')
  have rightTri (e : Triangle h c) (he : ¬ firstSide e) : Goes label u v (T e) U := by
    have he' : ¬ (ri e).val<c := by cases e <;> exact he
    exact .join (trow e) (s.rowRight (ri e) (by omega))
  have freeAnchor : Goes label u v L none ∨ Goes label u v U none := by
    obtain ⟨e,he⟩ := hfree
    by_cases hb : firstSide e
    · exact Or.inl (.join (walk_reverse (leftTri e hb)) (tfree e he))
    · exact Or.inr (.join (walk_reverse (rightTri e hb)) (tfree e he))
  have leftRoute : Goes label u v L none ∨ Goes label u v L U := by
    obtain ⟨e,he,honly⟩ := leftSingle
    by_cases hz : label e=u ∨ label e=v
    · exact Or.inl (.join (walk_reverse (leftTri e he)) (tfree e hz))
    · have hz₁ : label e≠u := fun H => hz (.inl H)
      have hz₂ : label e≠v := fun H => hz (.inr H)
      obtain ⟨f,hne,heq⟩ := hpair e hz₁ hz₂
      have hf : ¬ firstSide f := fun H => hne (honly f H heq)
      exact Or.inr (.join (walk_reverse (leftTri e he)) (.join (tHop ⟨hz₁,hz₂⟩ heq) (rightTri f hf)))
  have rightRoute : Goes label u v U none ∨ Goes label u v U L := by
    obtain ⟨e,he,honly⟩ := rightSingle
    by_cases hz : label e=u ∨ label e=v
    · exact Or.inl (.join (walk_reverse (rightTri e he)) (tfree e hz))
    · have hz₁ : label e≠u := fun H => hz (.inl H)
      have hz₂ : label e≠v := fun H => hz (.inr H)
      obtain ⟨f,hne,heq⟩ := hpair e hz₁ hz₂
      have hf : firstSide f := by by_contra! H; exact hne (honly f H heq)
      exact Or.inr (.join (walk_reverse (rightTri e he)) (.join (tHop ⟨hz₁,hz₂⟩ heq) (leftTri f hf)))
  have anchors : Goes label u v L none ∧ Goes label u v U none := by
    rcases leftRoute with hL | hLU
    · rcases rightRoute with hU | hUL
      · exact ⟨hL,hU⟩
      · exact ⟨hL,.join hUL hL⟩
    · rcases freeAnchor with hL | hU
      · exact ⟨hL,.join (walk_reverse hLU) hL⟩
      · exact ⟨.join hLU hU,hU⟩
  have both := all_of_anchors s anchors.1 anchors.2
  have allT (e : Triangle h c) : Goes label u v (T e) none :=
    .join (trow e) (both.2 (ri e))
  intro a
  rcases a with _ | (e | (j | (j | j)))
  · exact .refl _
  · exact allT e
  · exact both.2 j
  · exact both.1 j
  · change Goes label u v (K j) none
    obtain ⟨e,he⟩ := hcover j
    have hprop : label e≠u ∧ label e≠v := he.symm ▸ j.property
    have hj : (⟨label e,hprop⟩ : Shared u v)=j := Subtype.ext he
    exact .join (walk_reverse (by rw [← hj]; exact tcolour e hprop)) (allT e)

/-- Changing the colour layer never changes row and column slot weights. -/
theorem row_slot {h c : Nat} {Z : Type*} [DecidableEq Z]
    (label : Triangle h c → Z) (u v : Z) (e : Triangle h c × Fin 3) (j : Fin h) :
    slot label u v e=some (.inl j) ↔ OddPathWiring.resource e=some (OddPathWiring.row j) := by
  rcases e with ⟨e,k⟩
  by_cases hk₀ : k=0
  · simp [slot,OddPathWiring.resource,OddPathWiring.row,hk₀]
  · by_cases hk₁ : k=1
    · simp [slot,OddPathWiring.resource,OddPathWiring.row,OddPathWiring.col,hk₀,hk₁]
    · by_cases hz : label e≠u ∧ label e≠v <;>
        by_cases hw : (zi e).val≠c ∧ (zi e).val≠miss h <;>
        simp [slot,OddPathWiring.resource,OddPathWiring.row,OddPathWiring.col,
          OddPathWiring.colour,hk₀,hk₁,hz,hw]

theorem col_slot {h c : Nat} {Z : Type*} [DecidableEq Z]
    (label : Triangle h c → Z) (u v : Z) (e : Triangle h c × Fin 3) (j : Fin h) :
    slot label u v e=some (.inr (.inl j)) ↔ OddPathWiring.resource e=some (OddPathWiring.col j) := by
  rcases e with ⟨e,k⟩
  by_cases hk₀ : k=0
  · simp [slot,OddPathWiring.resource,OddPathWiring.row,OddPathWiring.col,hk₀]
  · by_cases hk₁ : k=1
    · simp [slot,OddPathWiring.resource,OddPathWiring.row,OddPathWiring.col,hk₀,hk₁]
    · by_cases hz : label e≠u ∧ label e≠v <;>
        by_cases hw : (zi e).val≠c ∧ (zi e).val≠miss h <;>
        simp [slot,OddPathWiring.resource,OddPathWiring.row,OddPathWiring.col,
          OddPathWiring.colour,hk₀,hk₁,hz,hw]

theorem colour_slot {h c : Nat} {Z : Type*} [DecidableEq Z]
    (label : Triangle h c → Z) (u v : Z) (e : Triangle h c × Fin 3) (j : Shared u v) :
    slot label u v e=some (.inr (.inr j)) ↔ e.2=2 ∧ label e.1=j.val := by
  rcases e with ⟨e,k⟩
  have hk : k=0 ∨ k=1 ∨ k=2 := (by decide : ∀ t : Fin 3, t=0 ∨ t=1 ∨ t=2) k
  rcases hk with rfl | rfl | rfl
  · simp [slot,show (0:Fin 3)≠2 by decide]
  · simp [slot,show (1:Fin 3)≠0 by decide,show (1:Fin 3)≠2 by decide]
  · by_cases hh : label e≠u ∧ label e≠v
    · simp [slot,hh,show (2:Fin 3)≠0 by decide,show (2:Fin 3)≠1 by decide]
      exact Subtype.ext_iff
    · have hn : label e≠j.val := fun he => hh (he.symm ▸ j.property)
      simp [slot,hh,hn,show (2:Fin 3)≠0 by decide,show (2:Fin 3)≠1 by decide]

#print axioms connected
#print axioms row_slot
#print axioms col_slot
#print axioms colour_slot

end DensePrime.WeightedWiring
