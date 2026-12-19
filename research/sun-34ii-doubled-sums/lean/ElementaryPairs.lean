import BinaryMatching
import Mathlib.Data.Fintype.EquivFin
/-! Geometry of an involutive shift. This part is independent of the
eight-point finite certificate: there is no case search on group elements. -/
namespace Sun34.Elementary
open Finset Function Binary
variable {G I : Type*} [AddCommGroup G] [Fintype I]
def RowMatch (x t : I→G) : Prop :=
  ∃ σ : Equiv.Perm I, Injective fun i=>x i+t (σ i)

theorem constant (x t:I→G) (hx:Injective x) (u:G) (same:∀ i,t i=u) : RowMatch x t := by
  refine ⟨Equiv.refl _,fun {i j} e=>hx (add_right_cancel (b:=u) ?_)⟩
  simpa only [Equiv.refl_apply,same] using e

/-- On complete two-point orbits the two rows stay together; isolated rows
absorb any residual odd quota. In particular an even quota always works,
and on an odd number of rows every quota works. -/
theorem two_shift [DecidableEq G] (x t:I→G) (hx:Injective x) (u v:G) (exp2 : ∀ z:G,z+z=0)
    (labs : ∀ i,t i=u ∨ t i=v)
    (quota : (Finset.univ.filter (fun i=>t i=v)).card % 2=0 ∨ Fintype.card I % 2=1)
    : RowMatch x t := by
  classical
  by_cases eq:u=v
  · exact constant x t hx v (fun i=>(labs i).elim (·.trans eq) id)
  let δ := v-u
  have od : addOrderOf δ=2 := addOrderOf_eq_prime (by simpa [two_nsmul] using exp2 δ) (sub_ne_zero.mpr (Ne.symm eq))
  let T : Finset I := univ.filter (fun i=>t i=v)
  let S := Binary.rows x
  have size : S.card=Fintype.card I := by
    change (univ.image x).card=_
    rw [card_image_of_injective _ hx,card_univ]
  have ok : Allowed S δ T.card := by
    by_contra h
    have bad := reject_two od (size ▸ card_le_univ T) h
    have ev := even_stable od bad.1
    rcases quota with h|h
    · change T.card % 2=0 at h; omega
    · omega
  obtain ⟨P,hsub,hp,hcl⟩ := ok
  let A := univ.filter (fun i=>x i∈P)
  obtain ⟨σ,hσ⟩ := perm_mem A T ((pull_card x hx P hsub).trans hp)
  have label (i:I) : t (σ i) = if i∈A then v else u := by
    by_cases h:i∈A
    · simpa only [if_pos h] using (mem_filter.mp ((hσ i).mpr h)).2
    · have nh : t (σ i)≠v := fun e=>h ((hσ i).mp (mem_filter.mpr ⟨mem_univ _,e⟩))
      simpa only [if_neg h] using (labs (σ i)).resolve_right nh
  have closed {i j:I} (hi:i∈A) (e:x j=x i+δ) : j∈A :=
    mem_filter.mpr ⟨mem_univ _,e ▸ hcl _ (mem_filter.mp hi).2 (e ▸ mem_rows x j)⟩
  refine ⟨σ,?_⟩
  intro i j e
  change x i+t (σ i)=x j+t (σ j) at e
  rw [label,label] at e
  by_cases hi:i∈A <;> by_cases hj:j∈A <;> simp only [hi,hj,↓reduceIte] at e
  · exact hx (add_right_cancel e)
  · exfalso; apply hj; apply closed hi
    apply add_right_cancel (b:=u)
    calc x j+u=x i+v := e.symm
         _=(x i+δ)+u := by dsimp [δ]; abel
  · exfalso; apply hi; apply closed hj
    apply add_right_cancel (b:=u)
    calc x i+u=x j+v := e
         _=(x j+δ)+u := by dsimp [δ]; abel
  · exact hx (add_right_cancel e)

#print axioms two_shift
end Sun34.Elementary