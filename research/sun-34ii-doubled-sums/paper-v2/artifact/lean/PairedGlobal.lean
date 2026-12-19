import PairAllocation
import BinaryMatching
import Mathlib.GroupTheory.QuotientGroup.Basic

/-! Local-to-global theorem for blocks of an elementary 2-group. The
orientation is selected once by the two numbers of actual pair slots. -/
namespace Sun34.Paired
open Sun34.Pairs Finset
noncomputable section
open scoped Classical
variable {I G : Type*} [Fintype I] [AddCommGroup G]

def Local (H : Type*) [AddCommGroup H] : Prop :=
  ∀ (n : ℕ) (x y : Fin n → H), Function.Injective x →
    (∀ j : Fin (n/2),y (pos j 0)=y (pos j 1)) →
    ∃ π : Equiv.Perm (Fin n), Function.Injective fun i => x i+y (π i)

def tags (H : AddSubgroup G) (a : I→G) := univ.image (fun i => QuotientAddGroup.mk' H (a i))
def tag (H : AddSubgroup G) (a : I→G) (i : I) : ↥(tags H a) :=
  ⟨_,mem_image.mpr ⟨i,mem_univ _,rfl⟩⟩

theorem one_side (H : AddSubgroup G) (doubleZero : ∀ x:H, x+x=0)
    (lh : Local H) (a b : I→G) (ha : Function.Injective a)
    (β : G) (common : ∀ i, b i+b i-β∈H)
    (le : Fintype.card (PairIx (tag H a))≤Fintype.card (PairIx (tag H b))) :
    Matches a b false := by
  let s := tag H a
  let t := tag H b
  let q := QuotientAddGroup.mk' H
  obtain ⟨π,paired⟩ := pair_allocation s t le
  have pairShift {i j:I} (h : t i=t j) : b i+b i=b j+b j := by
    have e : q (b i)=q (b j) := congrArg Subtype.val h
    let u : H := ⟨b i-b j, QuotientAddGroup.eq_iff_sub_mem.mp e⟩
    have h0 : (b i-b j)+(b i-b j)=0 := congrArg Subtype.val (doubleZero u)
    calc b i+b i = ((b i-b j)+(b i-b j))+(b j+b j) := by abel
         _ = b j+b j := by rw [h0,zero_add]
  let h (i j:I) := a i+(b (π j)+b (π j))
  have cross (i k p z : I) (e : h i p=h k z) : s i=s k := by
    have common' (j:I) : q (b j+b j)=q β := QuotientAddGroup.eq_iff_sub_mem.mpr (common j)
    have he := congrArg q e
    change q (a i+(b (π p)+b (π p)))=q (a k+(b (π z)+b (π z))) at he
    exact Subtype.ext (add_right_cancel (by simpa only [map_add (f:=q) (a i),map_add (f:=q) (a k),common'] using he : q (a i)+q β=q (a k)+q β))
  obtain ⟨τ,ht⟩ := glue s h cross (by
    intro j
    let e := enum s j
    by_cases hne : Nonempty (Fib s j)
    · let z := Classical.choice hne
      let x (v:Fin (cap s j)) : H := ⟨a (e v)-a z,QuotientAddGroup.eq_iff_sub_mem.mp
          (congrArg Subtype.val ((e v).property.trans z.property.symm) : q (a (e v))=q (a z))⟩
      let y (v:Fin (cap s j)) : H := ⟨b (π (e v))+b (π (e v))-β,common _⟩
      have hx : Function.Injective x := by
        intro i k he
        apply e.injective
        exact Subtype.ext (ha (sub_left_inj.mp (congrArg Subtype.val he)))
      have hys (v : Fin (cap s j /2)) : y (pos v 0)=y (pos v 1) := by
        apply Subtype.ext
        exact congrArg (fun x => x-β) (pairShift (paired ⟨j,v⟩))
      obtain ⟨ξ,hξ⟩ := lh _ x y hx hys
      refine ⟨e.symm.trans (ξ.trans e),?_⟩
      intro i k he
      obtain ⟨i,rfl⟩ := e.surjective i
      obtain ⟨k,rfl⟩ := e.surjective k
      apply congrArg e
      apply hξ
      apply Subtype.ext
      have he' : a (e i)+(b (π (e (ξ i)))+b (π (e (ξ i))))=a (e k)+(b (π (e (ξ k)))+b (π (e (ξ k)))) := by simpa [h] using he
      change (a (e i)-a z)+(b (π (e (ξ i)))+b (π (e (ξ i)))-β)=(a (e k)-a z)+(b (π (e (ξ k)))+b (π (e (ξ k)))-β)
      calc _ = (a (e i)+(b (π (e (ξ i)))+b (π (e (ξ i)))))-a z-β := by abel
           _ = (a (e k)+(b (π (e (ξ k)))+b (π (e (ξ k)))))-a z-β := by rw [he']
           _ = _ := by abel
    · exact ⟨Equiv.refl _,fun i => (hne ⟨i⟩).elim⟩)
  exact ⟨τ.trans π,ht⟩

/-- Both doubled sets lie in cosets of H, but A and B themselves need not
lie in H or even in a finite ambient group. -/
theorem global_of_local (H : AddSubgroup G) (doubleZero : ∀ x:H, x+x=0)
    (lh : Local H) (a b : I→G) (ha : Function.Injective a) (hb : Function.Injective b)
    (α β : G) (ca : ∀ i,a i+a i-α∈H) (cb : ∀ i,b i+b i-β∈H) : EitherMatch a b := by
  rcases le_total (Fintype.card (PairIx (tag H a))) (Fintype.card (PairIx (tag H b))) with h|h
  · exact Or.inl (one_side H doubleZero lh a b ha β cb h)
  · exact Or.inr (Binary.reverse_match _ _ (one_side H doubleZero lh b a hb α ca h))

#print axioms global_of_local
end
end Sun34.Paired