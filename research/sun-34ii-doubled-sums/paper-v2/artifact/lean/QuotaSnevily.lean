import OddSnevily
import PairAllocation
import BinaryMatching
import TwoRowAllocation

/-! Conditional only on finite odd-order Snevily. Inputs are labelled:
the per-row quota is a genuine permutation, and the final map is obtained
by rearranging *within* these same rows. -/
namespace Sun34.Quota
open Pairs Finset
open scoped Classical
universe u v
variable {I E Q :Type*} [Fintype I] [Fintype E] [AddCommGroup E] [AddCommGroup Q]

theorem fromAssignment (hS : OddPart.FiniteOddSnevily)
    (he : ∀ e:E,e+e=0) (hq : ∀ z:Q,z+z=0→z=0)
    (a b : I→E×Q) (ha : Function.Injective a)
    (π : Equiv.Perm I) (distinct : ∀ i j, (a i).1=(a j).1 →
      (b (π i)).2=(b (π j)).2 → i=j) : Matches a b false := by
  classical
  let s (i:I) := (a i).1
  let h (i j:I) := a i+(b (π j)+b (π j))
  have first (i j:I) : (h i j).1=s i := by change (a i).1+((b (π j)).1+(b (π j)).1)=_; rw [he,add_zero]
  obtain ⟨τ,hτ⟩ := glue s h (fun i k p q eq => by simpa only [first] using congrArg Prod.fst eq) (by
    intro row
    let e := enum s row
    let x (i:Fin (cap s row)) := (a (e i)).2
    let y (i:Fin (cap s row)) := (b (π (e i))).2+(b (π (e i))).2
    have hx : Function.Injective x := by
      intro i j eq
      exact e.injective (Subtype.ext (ha (Prod.ext ((e i).property.trans (e j).property.symm) eq)))
    have hy : Function.Injective y := by
      intro i j eq
      apply e.injective; apply Subtype.ext
      apply distinct _ _ ((e i).property.trans (e j).property.symm)
      apply sub_eq_zero.mp; apply hq
      calc _ = ((b (π (e i))).2+(b (π (e i))).2)-((b (π (e j))).2+(b (π (e j))).2) := by abel
           _ = 0 := sub_eq_zero.mpr eq
    obtain ⟨t,ht⟩ := OddPart.arbitrary hS hq x y hx hy
    refine ⟨e.symm.trans (t.trans e),?_⟩
    intro i j eq
    obtain ⟨i,rfl⟩ := e.surjective i
    obtain ⟨j,rfl⟩ := e.surjective j
    apply congrArg e; apply ht
    simpa [x,y,h] using congrArg Prod.snd eq)
  exact ⟨τ.trans π,hτ⟩

private def halves {I Q:Type*} [Fintype I] (a : I→ZMod 2×Q) (v:ZMod 2) :=
  univ.filter (fun i=>(a i).1=v)

private theorem larger {I Q:Type*} [Fintype I] (a:I→ZMod 2×Q) :
    ∃ u : ZMod 2, (halves a u)ᶜ.card≤(halves a u).card := by
  classical
  have eqc : (halves a 0)ᶜ=halves a 1 := by
    ext i; simp only [halves,mem_compl,mem_filter,mem_univ,true_and]
    exact (by decide : ∀ x:ZMod 2,x≠0↔x=1) _
  rcases le_total (halves a 1).card (halves a 0).card with h|h
  · exact ⟨0,by rwa [eqc]⟩
  · exact ⟨1,by simpa only [←eqc,compl_compl] using h⟩

private theorem side (hS : OddPart.FiniteOddSnevily) (hq : ∀ z:Q,z+z=0→z=0)
    (a b:I→ZMod 2×Q) (ha:Function.Injective a) (hb:Function.Injective b)
    (u v:ZMod 2) (alarge:(halves a u)ᶜ.card≤(halves a u).card)
    (top : (halves a u).card≤(halves b v).card) : Matches a b false := by
  classical
  let A := halves a u
  let B := halves b v
  have low : Bᶜ.card≤A.card := by
    have ca := card_compl_add_card A
    have cb := card_compl_add_card B
    change Aᶜ.card≤A.card at alarge; change A.card≤B.card at top; omega
  have ib : Set.InjOn (fun i=>(b i).2) (B:Finset I) := by
    intro i hi j hj h
    exact hb (Prod.ext ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm) h)
  have ic : Set.InjOn (fun i=>(b i).2) (Bᶜ:Finset I) := by
    intro i hi j hj h
    have ni : (b i).1≠v := fun e=>(mem_compl.mp hi) (mem_filter.mpr ⟨mem_univ _,e⟩)
    have nj : (b j).1≠v := fun e=>(mem_compl.mp hj) (mem_filter.mpr ⟨mem_univ _,e⟩)
    exact hb (Prod.ext ((by decide : ∀ x y z:ZMod 2,x≠z→y≠z→x=y) _ _ _ ni nj) h)
  obtain ⟨P,hp,ip,jp⟩ := TwoRow.rebalance B _ ib ic A.card low top
  obtain ⟨π,hπ⟩ := Binary.perm_mem A P hp.symm
  apply fromAssignment hS (by decide : ∀ z:ZMod 2,z+z=0) hq a b ha π
  intro i j h e
  have same : i∈A ↔ j∈A := by simp only [A,halves,mem_filter,mem_univ,true_and,h]
  by_cases hi:i∈A
  · exact π.injective (ip ((hπ i).2 hi) ((hπ j).2 (same.mp hi)) e)
  · exact π.injective (jp (mem_compl.mpr ((hπ i).not.mpr hi)) (mem_compl.mpr ((hπ j).not.mpr (same.not.mp hi))) e)

theorem twoRow (hS : OddPart.FiniteOddSnevily) (hq : ∀ z:Q,z+z=0→z=0)
    (a b:I→ZMod 2×Q) (ha:Function.Injective a) (hb:Function.Injective b) : EitherMatch a b := by
  classical
  obtain ⟨u,hu⟩ := larger a
  obtain ⟨v,hv⟩ := larger b
  rcases le_total (halves a u).card (halves b v).card with h|h
  · exact Or.inl (side hS hq a b ha hb u v hu h)
  · exact Or.inr (Binary.reverse_match _ _ (side hS hq b a hb ha v u hv h))

#print axioms fromAssignment
#print axioms twoRow
end Sun34.Quota