import FullBlocks
/-! Solve the cross-coset gluing exactly once. Each local proof may work in any
coordinate presentation of the subgroup via an injective additive map. -/
namespace Sun34.Glue
open Pairs Paired Full
open scoped Classical
noncomputable section
variable {I G K :Type*} [Fintype I] [AddCommGroup G] [AddCommGroup K]
variable (H:AddSubgroup G) (a b:I→G) (β:G) (common:∀i,b i+b i-β∈H) (π:Equiv.Perm I)
def color (i:I) : H := ⟨b i+b i-β,common i⟩
theorem fromLocal (iso:H≃+K) (localProof : ∀j:Tags H a,∃ τ:Equiv.Perm (Block H a j),
    Function.Injective fun i:Block H a j =>
      iso (coord H a j i)+iso (color H b β common (π (τ i)))) : Matches a b false := by
  let q:=QuotientAddGroup.mk' H
  let h (i j:I):=a i+(b (π j)+b (π j))
  have c (v:I):q (b v+b v)=q β := QuotientAddGroup.eq_iff_sub_mem.mpr (common v)
  have cross (i k p z:I) (e:h i p=h k z):tag H a i=tag H a k := by
    have ee:=congrArg q e
    change q (a i+(b (π p)+b (π p)))=q (a k+(b (π z)+b (π z))) at ee
    exact Subtype.ext (add_right_cancel (by simpa only [map_add (f:=q) (a i),map_add (f:=q) (a k),c] using ee: q (a i)+q β=q (a k)+q β))
  obtain ⟨τ,ht⟩:=glue (tag H a) h cross (by
    intro j; obtain ⟨ξ,hξ⟩:=localProof j
    refine ⟨ξ,fun {u v} eq=>hξ ?_⟩
    change iso (coord H a j u)+iso (color H b β common (π (ξ u))) = iso (coord H a j v)+iso (color H b β common (π (ξ v)))
    rw [←map_add,←map_add]
    apply congrArg iso
    apply Subtype.ext
    let O:=a (origin H a j)
    have he : a u+(b (π (ξ u))+b (π (ξ u)))=a v+(b (π (ξ v))+b (π (ξ v))) := eq
    change (a u-O)+(b (π (ξ u))+b (π (ξ u))-β)=(a v-O)+(b (π (ξ v))+b (π (ξ v))-β)
    calc _ = (a u+(b (π (ξ u))+b (π (ξ u))))-O-β := by abel
         _ = (a v+(b (π (ξ v))+b (π (ξ v))))-O-β := by rw [he]
         _ = _ := by abel)
  exact ⟨τ.trans π,ht⟩

theorem transport {J L:Type*} (e:J≃L) (x t:L→K)
    (localProof : ∃σ:Equiv.Perm J,Function.Injective fun j=>x (e j)+t (e (σ j))):
    ∃σ:Equiv.Perm L,Function.Injective fun l=>x l+t (σ l) := by
  obtain ⟨σ,hσ⟩:=localProof
  refine ⟨e.symm.trans (σ.trans e),?_⟩
  intro i j eq; obtain ⟨i,rfl⟩:=e.surjective i; obtain ⟨j,rfl⟩:=e.surjective j
  apply congrArg e; apply hσ; simpa only [Equiv.trans_apply,Equiv.symm_apply_apply] using eq

#print axioms fromLocal
end
end Sun34.Glue