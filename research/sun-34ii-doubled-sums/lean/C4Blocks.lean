import FullBlocks
import FourSlots
import Mathlib.Data.ZMod.Basic

/-! Canonical pair slots in an arbitrary input family. Two slots in a
full C₄-coset and one in every antipodal pair. This simultaneously
describes demands and supplies; no accidental repeated label is counted. -/
namespace Sun34.C4Blocks
open Pairs Paired Full
open scoped Classical
noncomputable section
variable {I G :Type*} [Fintype I] [AddCommGroup G]
variable (H:AddSubgroup G) [Fintype H] (h4:H≃+ZMod 4)
variable (a:I→G) (ha:Function.Injective a)

def rigid (j:Tags H a) : Prop := Fintype.card (Block H a j)=2 ∧
  ∀ x y:Block H a j,a x+a x=a y+a y
def Rig := {j : Tags H a // rigid H a j}
instance rigFin : Fintype (Rig H a) := by unfold Rig; infer_instance
abbrev Fulls := FullIx H a
abbrev AllPairs := (Fulls H a × Fin 2) ⊕ Rig H a

def cell (i v:Fin 2) : ZMod 4 := (i.val:ZMod 4)+2*(v.val:ZMod 4)
private theorem cell_inj : ∀ i v j w:Fin 2,cell i v=cell j w → i=j ∧ v=w := by decide +kernel
private theorem cell_double : ∀ i:Fin 2,cell i 0+cell i 0=cell i 1+cell i 1 := by decide +kernel

def rr (j:Rig H a) : Fin 2≃Block H a j.val := (Fintype.equivFinOfCardEq j.property.1).symm
def pt (p:AllPairs H a) (v:Fin 2) : I :=
  match p with
  | .inl (j,i) => fullSlot H a ha (j,h4.symm (cell i v))
  | .inr j => (rr H a j v).val

def mark : Fulls H a × Fin 2 ↪ AllPairs H a := Function.Embedding.inl

theorem slot_full_tag (j:Fulls H a) (i v:Fin 2) :
    tag H a (pt H h4 a ha (.inl (j,i)) v)=j.val :=
  ((fullEquiv H a ha j).symm (h4.symm (cell i v))).property

theorem slot_rig_tag (j:Rig H a) (v:Fin 2) : tag H a (pt H h4 a ha (.inr j) v)=j.val :=
  (rr H a j v).property

def points : AllPairs H a×Fin 2 ↪ I where
  toFun p:= pt H h4 a ha p.1 p.2
  inj' := by
    rintro ⟨⟨j,i⟩|j,v⟩ ⟨⟨k,l⟩|k,w⟩ eq
    · have e := (fullSlot H a ha).injective eq
      have e1 : j=k := congrArg Prod.fst e
      have e2 := h4.symm.injective (congrArg Prod.snd e)
      obtain ⟨e3,e4⟩ := cell_inj i v l w e2
      subst k; subst l; subst w; rfl
    · have ej : j.val=k.val := (slot_full_tag H h4 a ha j i v).symm.trans
          ((congrArg (tag H a) eq).trans (slot_rig_tag H h4 a ha k w))
      have h0 := j.property; have h1 := k.property.1
      change Fintype.card (Block H a k.val)=2 at h1
      rw [←ej] at h1; rw [h0] at h1
      have hsz : Fintype.card H=4 := by simpa using Fintype.card_congr h4.toEquiv
      omega
    · have ej : j.val=k.val := (slot_rig_tag H h4 a ha j v).symm.trans
          ((congrArg (tag H a) eq).trans (slot_full_tag H h4 a ha k l w))
      have h0 := k.property; have h1 := j.property.1
      change Fintype.card (Block H a j.val)=2 at h1
      rw [ej] at h1; rw [h0] at h1
      have hsz : Fintype.card H=4 := by simpa using Fintype.card_congr h4.toEquiv
      omega
    · have ej : j=k := Subtype.ext ((slot_rig_tag H h4 a ha j v).symm.trans
          ((congrArg (tag H a) eq).trans (slot_rig_tag H h4 a ha k w)))
      subst k
      have ev : v=w := (rr H a j).injective (Subtype.ext eq)
      subst w; rfl

theorem same_label (p:AllPairs H a) :
    a (pt H h4 a ha p 0)+a (pt H h4 a ha p 0)=a (pt H h4 a ha p 1)+a (pt H h4 a ha p 1) := by
  cases p with
  | inr k => exact k.property.2 (rr H a k 0) (rr H a k 1)
  | inl q =>
    obtain ⟨j,i⟩ := q
    let O := a (origin H a j.val)
    have desc (v:Fin 2) : a (pt H h4 a ha (.inl (j,i)) v)-O=(h4.symm (cell i v):H) := by
      exact congrArg Subtype.val ((fullEquiv H a ha j).apply_symm_apply (h4.symm (cell i v)))
    have hdiff : a (pt H h4 a ha (.inl (j,i)) 0)-O+(a (pt H h4 a ha (.inl (j,i)) 0)-O)=
        a (pt H h4 a ha (.inl (j,i)) 1)-O+(a (pt H h4 a ha (.inl (j,i)) 1)-O) := by
      rw [desc,desc]
      exact congrArg Subtype.val (by simpa only [map_add] using congrArg h4.symm (cell_double i))
    let z (v:Fin 2):=a (pt H h4 a ha (.inl (j,i)) v)
    change z 0+z 0=z 1+z 1
    calc z 0+z 0 = ((z 0-O)+(z 0-O))+(O+O) := by abel
         _ = ((z 1-O)+(z 1-O))+(O+O) := congrArg (·+(O+O)) hdiff
         _ = _ := by abel

theorem card_pairs : Fintype.card (AllPairs H a)=2*Fintype.card (Fulls H a)+Fintype.card (Rig H a) := by
  simp [Fintype.card_sum,Fintype.card_prod,Nat.mul_comm]

#print axioms points
#print axioms same_label
end
end Sun34.C4Blocks