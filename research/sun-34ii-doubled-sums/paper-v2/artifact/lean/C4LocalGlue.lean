import C4Blocks
import BlockGlue
import FourLocal
import Mathlib.Tactic.FinCases
namespace Sun34.C4Blocks
open Pairs Paired Full
open scoped Classical
noncomputable section
variable {I G:Type*} [Fintype I] [AddCommGroup G]
variable (H:AddSubgroup G) [Fintype H] (h4:H≃+ZMod 4) (a:I→G) (ha:Function.Injective a)

abbrev XX (j:Tags H a) (i:Block H a j) := h4 (coord H a j i)
abbrev LocalMatch {S:Type*} (x t:S→ZMod 4) :=
  ∃σ:Equiv.Perm S,Function.Injective fun z=>x z+t (σ z)

include ha in
theorem flexBlock (j:Tags H a) (nf:Fintype.card (Block H a j)≠4) (nr:¬rigid H a j)
    (t:Block H a j→ZMod 4):LocalMatch (XX H h4 a j) t := by
  let n:=Fintype.card (Block H a j)
  let e:= (Fintype.equivFin (Block H a j)).symm
  let x := XX H h4 a j
  have hx :Function.Injective x:=h4.injective.comp (coord_injective H a ha j)
  have hn : n≤4 := by simpa [n] using Fintype.card_le_of_injective x hx
  have hn0 : 0<n := Fintype.card_pos_iff.mpr ⟨origin H a j⟩
  apply Glue.transport e x t
  apply FourLocal.flexible (fun i=>x (e i)) (fun i=>t (e i)) (hx.comp e.injective)
  by_cases h1:n=1
  · exact Or.inl h1
  by_cases h3:n=3
  · exact Or.inr (Or.inl h3)
  have h2:n=2 := by change n≠4 at nf; omega
  refine Or.inr (Or.inr ⟨h2,?_⟩)
  by_contra! flat
  apply nr; refine ⟨h2,?_⟩
  intro i l; obtain ⟨u,rfl⟩:=e.surjective i; obtain ⟨v,rfl⟩:=e.surjective l
  have he:=flat u v
  have hq : coord H a j (e u)+coord H a j (e u)=coord H a j (e v)+coord H a j (e v) :=
    h4.injective (by simpa only [map_add] using he)
  have hz:=congrArg Subtype.val hq
  change (a (e u)-a (origin H a j))+(a (e u)-a (origin H a j))=
      (a (e v)-a (origin H a j))+(a (e v)-a (origin H a j)) at hz
  let O:=a (origin H a j)
  calc _ = ((a (e u)-O)+(a (e u)-O))+(O+O) := by abel
       _ = ((a (e v)-O)+(a (e v)-O))+(O+O) := congrArg (·+(O+O)) hz
       _ = _ := by abel

def pair4 (k:Fin 4):Fin 2 := ⟨k.val/2,by omega⟩
def side4 (k:Fin 4):Fin 2 := ⟨k.val%2,by omega⟩
def tab4 (k:Fin 4):ZMod 4 := cell (pair4 k) (side4 k)
def tabEquiv:Fin 4≃ZMod 4 := Equiv.ofBijective tab4 (by decide +kernel)
def enum4 (j:FullIx H a) : Fin 4 ≃ Block H a j.val :=
  tabEquiv.trans (h4.symm.toEquiv.trans (fullEquiv H a ha j).symm)

theorem fullBlock (j:FullIx H a) (t:Block H a j.val→ZMod 4) (u v:ZMod 4)
    (eq:∀z:Fin 4,t (enum4 H h4 a ha j z)=if z.val<2 then u else v)
    (par:u+u=v+v) : LocalMatch (XX H h4 a j.val) t := by
  let e := enum4 H h4 a ha j
  let x:=XX H h4 a j.val
  apply Glue.transport e x t
  obtain ⟨σ,hσ⟩:=FourLocal.full (fun z=>x (e z)) ((h4.injective.comp (coord_injective H a ha _)).comp e.injective) u v par
  exact ⟨σ,by simpa only [e,eq] using hσ⟩

include ha in
theorem rigidBlock (j:Rig H a) (t:Block H a j.val→ZMod 4)
    (hp:t (rr H a j 0)=t (rr H a j 1)) : LocalMatch (XX H h4 a j.val) t := by
  let x:=XX H h4 a j.val
  apply Glue.transport (rr H a j) x t
  apply FourLocal.paired (fun i=>x (rr H a j i)) (fun i=>t (rr H a j i)) ((h4.injective.comp (coord_injective H a ha _)).comp (rr H a j).injective)
  intro z y; fin_cases z <;> fin_cases y <;> first | rfl | exact hp | exact hp.symm

#print axioms flexBlock
#print axioms fullBlock
end
end Sun34.C4Blocks