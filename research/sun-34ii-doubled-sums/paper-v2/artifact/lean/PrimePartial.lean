import FullBlocks

namespace Sun34.Full
open Pairs Paired Finset
noncomputable section
open scoped Classical
variable {I G : Type*} [Fintype I] [AddCommGroup G]
variable (H : AddSubgroup G) [Fintype H]

private theorem reflected_coord (a b : I→G) (ha : Function.Injective a) (hb : Function.Injective b)
    (π : Equiv.Perm I) (j : FullIx H a) (k : FullIx H b)
    (hr : ∀ v:H,π (fullSlot H a ha (j,v))=fullSlot H b hb (k,-v)) (x : Block H a j.val) :
    b (π x)=b (origin H b k.val) - (a x - a (origin H a j.val)) := by
  let v := (fullEquiv H a ha j) x
  have ex : fullSlot H a ha (j,v)=x.val :=
    congrArg Subtype.val ((fullEquiv H a ha j).symm_apply_apply x)
  let y := (fullEquiv H b hb k).symm (-v)
  have ey : π x=y.val := by rw [←ex]; exact hr v
  have ev : coord H b k.val y= -v := (fullEquiv H b hb k).apply_symm_apply _
  have ev' : b y-b (origin H b k.val)= -(a x-a (origin H a j.val)) := congrArg Subtype.val ev
  rw [ey]; rw [sub_eq_iff_eq_add] at ev'; rw [ev']; abel

private theorem fill (a b : I→G) (ha : Function.Injective a) (hb : Function.Injective b)
    (sm : Partial H) (β:G) (common : ∀ i,b i+b i-β∈H)
    (le : Fintype.card (FullIx H a)≤Fintype.card (FullIx H b)) : Matches a b false := by
  let q := QuotientAddGroup.mk' H
  let s := tag H a
  obtain ⟨π,refls⟩ := full_refl H a b ha hb le
  let h (i j:I) := a i+(b (π j)+b (π j))
  have cross (i k p z : I) (e : h i p=h k z) : s i=s k := by
    have common' (j:I) : q (b j+b j)=q β := QuotientAddGroup.eq_iff_sub_mem.mpr (common j)
    have he := congrArg q e
    change q (a i+(b (π p)+b (π p)))=q (a k+(b (π z)+b (π z))) at he
    exact Subtype.ext (add_right_cancel (by simpa only [map_add (f:=q) (a i),map_add (f:=q) (a k),common'] using he : q (a i)+q β=q (a k)+q β))
  obtain ⟨τ,ht⟩ := glue s h cross (by
    intro j
    by_cases hf : Fintype.card (Block H a j)=Fintype.card H
    · let j' : FullIx H a := ⟨j,hf⟩
      obtain ⟨k,hk⟩ := refls j'
      let A := a (origin H a j)
      let B := b (origin H b k.val)
      have desc (i : Block H a j) : b (π i)=B-(a i-A) := reflected_coord H a b ha hb π j' k hk i
      have val' (i : Block H a j) : h i i = (A+A+B+B)-a i := by
        change a i+(b (π i)+b (π i))=_
        rw [desc]; abel
      refine ⟨Equiv.refl _,?_⟩
      intro i k eq
      change h i i=h k k at eq
      rw [val',val'] at eq
      exact Subtype.ext (ha (sub_right_inj.mp eq))
    · have base : Fintype.card (Block H a j)=cap s j := by
        simpa only [Fintype.card_fin] using (Fintype.card_congr (enum s j).symm)
      have lt0 : Fintype.card (Block H a j) < Fintype.card H := lt_of_le_of_ne
          (Fintype.card_le_of_injective _ (coord_injective H a ha j)) hf
      have lt : cap s j < Fintype.card H := base ▸ lt0
      let e := enum s j
      let x (i:Fin (cap s j)) := coord H a j (e i)
      let y (i:Fin (cap s j)) : H := ⟨b (π (e i))+b (π (e i))-β,common _⟩
      obtain ⟨ξ,hξ⟩ := sm _ lt x y ((coord_injective H a ha j).comp e.injective)
      refine ⟨e.symm.trans (ξ.trans e),?_⟩
      intro i k eq
      obtain ⟨i,rfl⟩ := e.surjective i
      obtain ⟨k,rfl⟩ := e.surjective k
      apply congrArg e
      apply hξ
      apply Subtype.ext
      have ee : a (e i)+(b (π (e (ξ i)))+b (π (e (ξ i))))=a (e k)+(b (π (e (ξ k)))+b (π (e (ξ k)))) := by simpa [h] using eq
      let A := a (origin H a j)
      change (a (e i)-A)+(b (π (e (ξ i)))+b (π (e (ξ i)))-β)=(a (e k)-A)+(b (π (e (ξ k)))+b (π (e (ξ k)))-β)
      calc _ = (a (e i)+(b (π (e (ξ i)))+b (π (e (ξ i)))))-A-β := by abel
           _ = (a (e k)+(b (π (e (ξ k)))+b (π (e (ξ k)))))-A-β := by rw [ee]
           _ = _ := by abel)
  exact ⟨τ.trans π,ht⟩

theorem global_of_partial (sm : Partial H) (a b : I→G) (ha : Function.Injective a) (hb : Function.Injective b)
    (α β:G) (ca : ∀ i,a i+a i-α∈H) (cb : ∀ i,b i+b i-β∈H) : EitherMatch a b := by
  rcases le_total (Fintype.card (FullIx H a)) (Fintype.card (FullIx H b)) with h|h
  · exact Or.inl (fill H a b ha hb sm β cb h)
  · exact Or.inr (Binary.reverse_match _ _ (fill H b a hb ha sm α ca h))

#print axioms global_of_partial
end
end Sun34.Full