import PlaneQuartet
import Mathlib.Data.Fin.Tuple.Basic

namespace Sun34.Elementary
open Function Finset

/-- A triple of tags fits the prescribed complement of any point of the
affine F₂-plane. Complete the labels to a zero-sum four-tuple and translate
the resulting row assignment, rather than enumerating triples. -/
theorem triple (t:Fin 3→Plane) (u:Plane) : Fits {v:Plane|v≠u} t := by
  let a:=t 0+t 1+t 2
  let s:Fin 4→Plane:=Fin.lastCases a t
  have h:s 0+s 1+s 2+s 3=0 := by
    change a+a=0
    exact (by decide +kernel : ∀ z:Plane,z+z=0) a
  have got:=(quartet s h).delete (Fin.last 3) u Fin.castSuccEmb
    (fun j eq=>by have q:=congrArg Fin.val eq; change j.val=3 at q; omega)
  simpa only [Function.comp_def,s,Fin.coe_castSuccEmb,Fin.lastCases_castSucc] using got

theorem missingOne {I G:Type*} [Fintype I] [Fintype G] [DecidableEq G]
    (x:I→G) (hx:Injective x) (count:Fintype.card G=Fintype.card I+1) :
    ∃ u:G,Set.range x={v:G|v≠u} := by
  classical
  let A:=univ.image x
  have sz:A.card=Fintype.card I := by simp [A,card_image_of_injective _ hx]
  have comp:Aᶜ.card=1 := by rw [card_compl,count,sz] <;> omega
  obtain ⟨u,hu⟩:=card_eq_one.mp comp
  refine ⟨u,?_⟩
  ext v
  have mem : v∈A ↔ v∈Set.range x := by simp [A,Set.mem_range]
  have out : v∉A ↔ v=u := by
    rw [←Finset.mem_compl,hu,mem_singleton]
  change v∈Set.range x ↔ v≠u
  exact mem.symm.trans (by simpa only [not_not] using not_congr out)
#print axioms triple
end Sun34.Elementary
