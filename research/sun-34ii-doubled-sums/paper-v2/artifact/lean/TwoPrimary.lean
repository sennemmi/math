import QuotaSnevily
import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Algebra.Module.Projective
import Mathlib.GroupTheory.QuotientGroup.Basic

/-! No finite generation assumption on the ambient group. Reduction to
two rows is internal, by separating the unique involution in G/2G over F₂. -/
namespace Sun34.Quota
variable {G :Type*} [AddCommGroup G]

private def dbl : G→+G := AddMonoidHom.id G + AddMonoidHom.id G

theorem twoPrimary (snevily : OddPart.FiniteOddSnevily)
    (noFour : ∀ x:G, (x+x)+(x+x)=0 → x+x=0)
    (uniqueInvolution : ∀ x y:G, x≠0 → y≠0 → x+x=0 → y+y=0 → x=y)
    {I:Type*} [Fintype I] (a b : I→G) (ha:Function.Injective a) (hb:Function.Injective b) :
    EitherMatch a b := by
  classical
  let D := (dbl (G:=G)).range
  let q := QuotientAddGroup.mk' D
  have noD : ∀ z:D, z+z=0→z=0 := by
    rintro ⟨z, x, rfl⟩ h
    apply Subtype.ext; apply noFour
    exact congrArg Subtype.val h
  have split : ∃ f:G→+ZMod 2, ∀ z:G,z+z=0→f z=0→z=0 := by
    by_cases H : ∃ u:G,u≠0 ∧ u+u=0
    · obtain ⟨u,hu,ht⟩ := H
      letI : Module (ZMod 2) (G ⧸ D) := QuotientAddGroup.zmodModule (H:=D) (fun x=>⟨x,by simp [dbl,two_nsmul]⟩)
      have qu : q u≠0 := by
        intro eq; obtain ⟨v,hv⟩ := (QuotientAddGroup.eq_zero_iff u).mp eq
        have vv : (v+v)+(v+v)=0 := by change dbl v+dbl v=0; rw [hv]; exact ht
        exact hu (hv.symm.trans (noFour v vv))
      letI : Fact (Nat.Prime 2) := ⟨by decide⟩
      letI : Module.Free (ZMod 2) (G ⧸ D) := Module.Free.of_divisionRing _ _
      obtain ⟨g,hg⟩ := Module.Projective.exists_dual_ne_zero (ZMod 2) qu
      refine ⟨g.toAddMonoidHom.comp q,?_⟩
      intro z hz z0
      by_contra nz
      have zu := uniqueInvolution z u nz hu hz ht
      exact hg (zu ▸ z0)
    · refine ⟨0,?_⟩; intro z h _; by_contra ne; exact H ⟨z,ne,h⟩
  obtain ⟨f,hf⟩ := split
  let F : G →+ ZMod 2×D := f.prod (dbl (G:=G)).rangeRestrict
  have inj : Function.Injective F := by
    intro x y he
    have zero : F (x-y)=0 := by rw [map_sub,he,sub_self]
    apply sub_eq_zero.mp; apply hf
    · exact congrArg (fun z : ZMod 2×D=>(z.2:G)) zero
    · exact congrArg Prod.fst zero
  have trans (s:Bool) (h:Matches (F∘a) (F∘b) s) : Matches a b s := by
    obtain ⟨σ,hσ⟩ := h
    refine ⟨σ,fun {i j} eq=>hσ ?_⟩
    cases s <;> simpa only [Function.comp_apply,value,Bool.true_eq_false,Bool.false_eq_true,
      ↓reduceIte,map_add] using congrArg F eq
  exact (twoRow snevily noD (F∘a) (F∘b) (inj.comp ha) (inj.comp hb)).imp (trans false) (trans true)

#print axioms twoPrimary
end Sun34.Quota