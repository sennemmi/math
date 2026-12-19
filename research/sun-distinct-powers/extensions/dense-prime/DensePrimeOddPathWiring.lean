import DensePrimeTriangleIncidence
import DensePrimeOddUnitPath

/-! Finite row/column/colour incidence for the odd-base two-layer path.
The connectivity and bit realization are separate modules. -/
namespace DensePrime.OddPathWiring

open DensePrime.IncidenceParity DensePrime.TriangleIncidence

abbrev Diag (h c : Nat) := {j : Fin h // j.val ≠ c}
abbrev Step (h : Nat) := Fin (h-1)
abbrev Triangle (h c : Nat) := Diag h c ⊕ Step h
def half (h : Nat) := (h+1)/2
def miss (h : Nat) := half h-1
abbrev Shared (h c : Nat) := {j : Fin h // j.val≠c ∧ j.val≠miss h}
abbrev Resource (h c : Nat) := Fin h ⊕ (Fin h ⊕ Shared h c)
abbrev Vertex (h c : Nat) := Option (Triangle h c ⊕ Resource h c)

def row {h c : Nat} (i : Fin h) : Resource h c := .inl i
def col {h c : Nat} (i : Fin h) : Resource h c := .inr (.inl i)
def colour {h c : Nat} (j : Shared h c) : Resource h c := .inr (.inr j)

def initial {h : Nat} (i : Step h) : Fin h := ⟨i.val, by have := i.isLt; omega⟩
def terminal {h : Nat} (i : Step h) : Fin h := ⟨i.val+1, by have := i.isLt; omega⟩
def tag {h : Nat} (i : Step h) : Fin h :=
  ⟨(i.val+half h)%h,Nat.mod_lt _ (by have := i.isLt; omega)⟩

def ri {h c : Nat} : Triangle h c → Fin h
  | .inl j => j.val
  | .inr i => initial i
def ci {h c : Nat} : Triangle h c → Fin h
  | .inl j => j.val
  | .inr i => terminal i
def zi {h c : Nat} : Triangle h c → Fin h
  | .inl j => j.val
  | .inr i => tag i

def resource {h c : Nat} (e : Triangle h c × Fin 3) : Option (Resource h c) :=
  if e.2=0 then some (row (ri e.1)) else
  if e.2=1 then some (col (ci e.1)) else
  if he : (zi e.1).val≠c ∧ (zi e.1).val≠miss h then some (colour ⟨zi e.1,he⟩)
  else none

theorem resource_row {h c : Nat} (e : Triangle h c) :
    resource (e,0)=some (row (ri e)) := by simp [resource]

theorem resource_col {h c : Nat} (e : Triangle h c) :
    resource (e,1)=some (col (ci e)) := by simp [resource,show (1:Fin 3)≠0 by decide]

theorem resource_colour {h c : Nat} (e : Triangle h c) (he : (zi e).val≠c ∧ (zi e).val≠miss h) :
    resource (e,2)=some (colour ⟨zi e,he⟩) := by
  simp [resource,he,show (2:Fin 3)≠0 by decide,show (2:Fin 3)≠1 by decide]

theorem resource_free {h c : Nat} (e : Triangle h c) (he : (zi e).val=c ∨ (zi e).val=miss h) :
    resource (e,2)=none := by
  have hn : ¬ ((zi e).val≠c ∧ (zi e).val≠miss h) := by
    intro h
    exact he.elim h.1 h.2
  simp [resource,hn,show (2:Fin 3)≠0 by decide,show (2:Fin 3)≠1 by decide]

abbrev Walk {h c : Nat} (a b : Vertex h c) : Prop :=
  Reach left (right resource) a b

theorem walk_reverse {V E : Type*} {L R : E → V} {a b : V}
    (w : Reach L R a b) : Reach L R b a := by
  induction w with
  | refl x => exact Reach.refl x
  | edge e => exact Reach.reverseEdge e
  | reverseEdge e => exact Reach.edge e
  | join _ _ hab hbc => exact Reach.join hbc hab

theorem incident {h c : Nat} (e : Triangle h c) (s : Fin 3) :
    Walk (some (.inl e)) ((resource (e,s)).map Sum.inr) :=
  Reach.edge (e,s)

theorem hop {h c : Nat} (a b : Triangle h c) (i j : Fin 3)
    (hs : resource (a,i)=resource (b,j)) :
    Walk (some (.inl a)) (some (.inl b)) := by
  have h := incident b j
  rw [← hs] at h
  exact Reach.join (incident a i) (walk_reverse h)

theorem tag_ne_missing {h : Nat} (hh : h%2=1) (i : Step h) :
    (tag i).val≠miss h := by
  let s := half h
  have hi := i.isLt
  have hs : 0<s ∧ s<h := by dsimp [s,half]; omega
  intro he
  change (i.val+s)%h=s-1 at he
  have hf : Nat.ModEq h (s+i.val) (s-1) := by
    change (s+i.val)%h=(s-1)%h
    rw [Nat.mod_eq_of_lt (by omega : s-1<h)]
    simpa only [Nat.add_comm] using he
  have he₂ := hf.add_right 1
  rw [show s-1+1=s by omega,show s+i.val+1=s+(i.val+1) by omega] at he₂
  have hmid : Nat.ModEq h (s+(i.val+1)) (s+0) := by simpa using he₂
  have hzero : Nat.ModEq h (i.val+1) 0 := Nat.ModEq.add_left_cancel' s hmid
  change (i.val+1)%h=0%h at hzero
  rw [Nat.mod_eq_of_lt (by omega : i.val+1<h),Nat.zero_mod] at hzero
  omega

#print axioms resource_colour
#print axioms resource_free
#print axioms walk_reverse
#print axioms incident
#print axioms hop
#print axioms tag_ne_missing

end DensePrime.OddPathWiring
