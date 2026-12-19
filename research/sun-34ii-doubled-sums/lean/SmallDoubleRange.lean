import ElementaryFour
import C4Engine
import SmallPrimeGlobal
import Mathlib.GroupTheory.SpecificGroups.KleinFour
import Mathlib.GroupTheory.SpecificGroups.Cyclic
namespace Sun34.Small
open Finset
open scoped Classical
noncomputable section
variable {I G:Type*} [Fintype I] [AddCommGroup G]

theorem card_bound (a:I→G) (H:AddSubgroup G) [Fintype H] (α:G) (h:∀i,a i+a i-α∈H):
    ((Binary.rows a).image (fun i=>i+i)).card≤Fintype.card H := by
  classical
  let S:Finset G:=univ.image (fun u:H=>(u:G)+α)
  have incl : (Binary.rows a).image (fun i=>i+i)⊆S := by
    intro x hx; obtain ⟨y,hy,rfl⟩:=mem_image.mp hx; obtain ⟨i,_,rfl⟩:=mem_image.mp hy
    exact mem_image.mpr ⟨⟨_,h i⟩,mem_univ _,sub_add_cancel _ _⟩
  exact (card_le_card incl).trans ((card_image_le (f:=fun u:H=>(u:G)+α)).trans_eq card_univ)

theorem atMostFive (a b:I→G) (ha:Function.Injective a) (hb:Function.Injective b)
    (H:AddSubgroup G) [Fintype H] (h:Fintype.card H≤5)
    (α β:G) (ca:∀ i,a i+a i-α∈H) (cb:∀ i,b i+b i-β∈H):EitherMatch a b := by
  classical
  by_cases small:Fintype.card H≤2
  · exact Binary.binary a b ha hb ((card_bound a H α ca).trans small) ((card_bound b H β cb).trans small)
  by_cases three:Fintype.card H=3
  · letI : Fact (Nat.Prime 3) := ⟨by decide⟩
    let e:H≃+ZMod 3:=addEquivOfPrimeCardEq (p:=3) (by simpa [Nat.card_eq_fintype_card] using three) (by simp [Nat.card_eq_fintype_card])
    exact global H (Or.inl ⟨e⟩) a b ha hb α β ca cb
  by_cases five:Fintype.card H=5
  · letI : Fact (Nat.Prime 5) := ⟨by decide⟩
    let e:H≃+ZMod 5:=addEquivOfPrimeCardEq (p:=5) (by simpa [Nat.card_eq_fintype_card] using five) (by simp [Nat.card_eq_fintype_card])
    exact global H (Or.inr ⟨e⟩) a b ha hb α β ca cb
  have four:Fintype.card H=4 := by omega
  have fourN:Nat.card H=4 := by simpa [Nat.card_eq_fintype_card] using four
  by_cases cyc:IsAddCyclic H
  · letI := cyc
    let e:H≃+ZMod 4:=addEquivOfAddCyclicCardEq (by simpa using fourN)
    exact C4Blocks.global H e a b ha hb α β ca cb
  · letI : IsAddKleinFour H := ⟨fourN,(not_isAddCyclic_iff_exponent_eq_prime (by decide : Nat.Prime 2) fourN).mp cyc⟩
    obtain ⟨e⟩:= (IsAddKleinFour.nonempty_addEquiv:Nonempty (H≃+(ZMod 2×ZMod 2)))
    apply Elementary.globalFour H (by omega) _ a b ha hb α β ca cb
    intro u;apply e.injective;rw [map_add,map_zero]
    exact (by decide +kernel : ∀x:ZMod 2×ZMod 2,x+x=0) _

def twice:AddMonoidHom G G:=AddMonoidHom.id G+AddMonoidHom.id G
theorem globalDoubleRange (a b:I→G) (ha:Function.Injective a) (hb:Function.Injective b)
    [Fintype (twice (G:=G)).range] (h:Fintype.card (twice (G:=G)).range≤5):EitherMatch a b :=
  atMostFive a b ha hb _ h 0 0 (fun i=>⟨a i,by simp [twice]⟩) (fun i=>⟨b i,by simp [twice]⟩)
#print axioms globalDoubleRange
end
end Sun34.Small