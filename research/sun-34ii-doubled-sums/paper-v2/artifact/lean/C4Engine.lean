import C4LocalGlue
import PrimePartial
namespace Sun34.C4Blocks
open Pairs Paired Full Glue
open scoped Classical
noncomputable section
variable {I G:Type*} [Fintype I] [AddCommGroup G]
variable (H:AddSubgroup G) [Fintype H] (h4:H≃+ZMod 4)
def parity (z:ZMod 4):Fin 2 := ⟨z.val%2,by omega⟩
private theorem samePar : ∀a b:ZMod 4,parity a=parity b→a+a=b+b := by decide +kernel

include h4 in
theorem one_side (a b:I→G) (ha:Function.Injective a) (hb:Function.Injective b)
    (β:G) (cb:∀i,b i+b i-β∈H)
    (le:Fintype.card (AllPairs H a)≤Fintype.card (AllPairs H b))
    (ex:2*Fintype.card (FullIx H a)<Fintype.card (AllPairs H b)) : Matches a b false := by
  let col (z:I) := h4 (color H b β cb z)
  let val (k:AllPairs H b) := col (pt H h4 b hb k 0)
  let par (k:AllPairs H b) := parity (val k)
  have only (p:AllPairs H b) (v:Fin 2) : col (pt H h4 b hb p v)=val p := by
    fin_cases v
    · rfl
    · apply congrArg h4; apply Subtype.ext
      exact congrArg (·-β) (same_label H h4 b hb p).symm
  obtain ⟨f,π,hπ,hp⟩:=FourSlots.allocate (points H h4 a ha) (points H h4 b hb) (mark H a) par le (FourSlots.enough par ex)
  have colour (p:AllPairs H a) (v:Fin 2) : col (π (pt H h4 a ha p v))=val (f p) := by
    have e:π (pt H h4 a ha p v)=pt H h4 b hb (f p) v := hπ p v
    rw [e]; exact only _ _
  apply fromLocal H a b β cb π h4
  intro j
  let t (v:Block H a j):=col (π v)
  have sizeH:Fintype.card H=4 := by simpa using Fintype.card_congr h4.toEquiv
  by_cases full:Fintype.card (Block H a j)=4
  · let u:FullIx H a:=⟨j,full.trans sizeH.symm⟩
    apply fullBlock H h4 a ha u t (val (f (.inl (u,0)))) (val (f (.inl (u,1))))
    · intro z; fin_cases z <;> first | exact colour (.inl (u,0)) 0 | exact colour (.inl (u,0)) 1 | exact colour (.inl (u,1)) 0 | exact colour (.inl (u,1)) 1
    · exact samePar _ _ (hp u)
  · by_cases rig:rigid H a j
    · let u:Rig H a:=⟨j,rig⟩
      exact rigidBlock H h4 a ha u t ((colour (.inr u) 0).trans (colour (.inr u) 1).symm)
    · exact flexBlock H h4 a ha j full rig t

/- When the strict inequality for spare pairs fails in both directions,
all rigid pairs vanish and the two full profiles have equal size. -/
include h4 in
theorem same_full (a b:I→G) (ha:Function.Injective a) (hb:Function.Injective b)
    (β:G) (cb:∀i,b i+b i-β∈H) (noR:Fintype.card (Rig H a)=0)
    (le:Fintype.card (FullIx H a)≤Fintype.card (FullIx H b)) : Matches a b false := by
  obtain ⟨π,refls⟩ := full_refl H a b ha hb le
  apply fromLocal H a b β cb π h4
  intro j
  let t (v:Block H a j):=h4 (color H b β cb (π v))
  have sizeH:Fintype.card H=4 := by simpa using Fintype.card_congr h4.toEquiv
  by_cases full:Fintype.card (Block H a j)=4
  · let jf:FullIx H a:=⟨j,full.trans sizeH.symm⟩
    obtain ⟨kk,refls⟩:=refls jf
    have desc (i:Block H a j): b (π i)=b (origin H b kk.val)-(a i-a (origin H a j)) := by
      let v: H := (fullEquiv H a ha jf) i
      have ex:fullSlot H a ha (jf,v)=i.val := congrArg Subtype.val ((fullEquiv H a ha jf).symm_apply_apply i)
      let y := (fullEquiv H b hb kk).symm (-v)
      have ep:π i=y.val := by rw [←ex]; exact refls v
      have ev:coord H b kk.val y= -v := (fullEquiv H b hb kk).apply_symm_apply _
      have hh:b y-b (origin H b kk.val)= -(a i-a (origin H a j)) := congrArg Subtype.val ev
      rw [ep,sub_eq_iff_eq_add.mp hh]; abel
    refine ⟨Equiv.refl _,?_⟩; intro v w eq
    change h4 (coord H a j v)+t v=h4 (coord H a j w)+t w at eq
    dsimp only [t] at eq; rw [←map_add,←map_add] at eq
    have eq':=congrArg Subtype.val (h4.injective eq)
    let A:=a (origin H a j); let B:=b (origin H b kk.val)
    change (a v-A)+(b (π v)+b (π v)-β)=(a w-A)+(b (π w)+b (π w)-β) at eq'
    rw [desc,desc] at eq'
    apply Subtype.ext; apply ha
    have hlast:=congrArg (fun z:G=>(B+B+A-β)-z) eq'
    dsimp only [B,A] at hlast ⊢
    convert hlast using 1 <;> abel
  · have nr : ¬rigid H a j := fun rig=>(Fintype.card_pos_iff.mpr ⟨(⟨j,rig⟩:Rig H a)⟩).ne' noR
    exact flexBlock H h4 a ha j full nr t

private theorem card_pairs' (a:I→G) : Fintype.card (AllPairs H a)=
    2*Fintype.card (FullIx H a)+Fintype.card (Rig H a) := card_pairs H a

include h4 in
theorem global (a b:I→G) (ha:Function.Injective a) (hb:Function.Injective b)
    (α β:G) (ca:∀i,a i+a i-α∈H) (cb:∀i,b i+b i-β∈H):EitherMatch a b := by
  by_cases ab : Fintype.card (AllPairs H a)≤Fintype.card (AllPairs H b)
  · by_cases extra:2*Fintype.card (FullIx H a)<Fintype.card (AllPairs H b)
    · exact Or.inl (one_side H h4 a b ha hb β cb ab extra)
    · have ea:=card_pairs' H a; have eb:=card_pairs' H b
      by_cases reverse:2*Fintype.card (FullIx H b)<Fintype.card (AllPairs H a)
      · exact Or.inr (Binary.reverse_match _ _ (one_side H h4 b a hb ha α ca (by omega) reverse))
      · exact Or.inl (same_full H h4 a b ha hb β cb (by omega) (by omega))
  · have ea:=card_pairs' H a; have eb:=card_pairs' H b
    exact Or.inr (Binary.reverse_match _ _ (one_side H h4 b a hb ha α ca (by omega) (by omega)))

#print axioms global
end
end Sun34.C4Blocks