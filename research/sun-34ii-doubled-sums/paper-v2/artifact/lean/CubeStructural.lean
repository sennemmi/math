import PlaneFibers
import CubeEven

/-! Complete structural proof in rank three. The finite Lean checks
inside the proof concern only linear coordinate identities or index positions,
never a list of matching inputs. This file has no dependency on the optional
finite-table certificate in CubeMain. -/
namespace Sun34.Elementary
open Geometry Pairs Function

theorem rankThreeLocal : Paired.Local E := by
  intro n x t hx hp
  have sz:=Fintype.card_le_of_injective x hx
  have n8:n≤8:=by simpa using sz
  by_cases small:n≤4
  · exact upToFour (by decide +kernel : ∀v:E,v+v=0) small x t hx hp
  have lower:5≤n:=by omega
  interval_cases n
  · exact five x t hx hp
  · exact six x t hx hp
  · exact seven x t hx hp
  · apply Fits.toMatch hx
    have onto:Surjective x := by
      exact ((Fintype.bijective_iff_injective_and_card x).mpr ⟨hx,by decide⟩).surjective
    rw [Set.range_eq_univ.mpr onto]
    exact eight t hp

/-- For arbitrary n and arbitrary ambient additive abelian G: when both
doubled sets lie in translates of the same subgroup that embeds in
F₂³, at least one direction always has a transversal. -/
theorem rankThree {I G:Type*} [Fintype I] [AddCommGroup G] (H:AddSubgroup G)
    (e:H→+E) (hinj:Injective e) (a b:I→G) (ha:Injective a) (hb:Injective b)
    (α β:G) (ca:∀ i,a i+a i-α∈H) (cb:∀ i,b i+b i-β∈H) : EitherMatch a b := by
  apply Paired.global_of_local H _ _ a b ha hb α β ca cb
  · intro u;apply hinj;rw [map_add,map_zero];exact (by decide +kernel : ∀v:E,v+v=0) _
  · intro n x t hx hp
    obtain ⟨π,hπ⟩:=rankThreeLocal n (e∘x) (e∘t) (hinj.comp hx) (fun j=>congrArg e (hp j))
    exact ⟨π,fun i j eq=>hπ (by simpa only [comp_apply,←map_add] using congrArg e eq)⟩
#print axioms rankThreeLocal
#print axioms rankThree
end Sun34.Elementary
