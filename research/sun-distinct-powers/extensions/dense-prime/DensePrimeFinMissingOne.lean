import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Card
import Lean.Elab.Tactic.Omega

/-! An injective enumeration of all but one finite residue is onto
the complement of the omitted residue. -/
namespace DensePrime.FinMissingOne

private def unskip {h : Nat} (z : Fin h) (y : {x : Fin h // x≠z}) : Fin (h-1) :=
  if hk : y.val.val<z.val then ⟨y.val.val,by have := z.isLt; omega⟩
  else ⟨y.val.val-1,by
    have h₁ := y.val.isLt
    have h₂ := z.isLt
    have h₃ : y.val.val≠z.val := fun he => y.property (Fin.ext he)
    omega⟩

private theorem unskip_injective {h : Nat} (z : Fin h) : Function.Injective (unskip z) := by
  intro a b he
  have ha : a.val.val≠z.val := fun h => a.property (Fin.ext h)
  have hb : b.val.val≠z.val := fun h => b.property (Fin.ext h)
  have hh := congrArg Fin.val he
  apply Subtype.ext; apply Fin.ext
  unfold unskip at hh
  by_cases h₁ : a.val.val<z.val <;> by_cases h₂ : b.val.val<z.val <;>
    simp only [h₁,h₂,dite_true,dite_false] at hh <;> omega

theorem surj_off {h : Nat} (f : Fin (h-1) → Fin h) (z : Fin h)
    (hf : Function.Injective f) (hz : ∀ j, f j≠z)
    (y : Fin h) (hy : y≠z) : ∃ j, f j=y := by
  let F : Fin (h-1) → {x : Fin h // x≠z} := fun j => ⟨f j,hz j⟩
  have hF : Function.Injective F := fun _ _ he => hf (congrArg Subtype.val he)
  have h := Finite.surjective_of_injective ((unskip_injective z).comp hF)
  obtain ⟨j,hj⟩ := h (unskip z ⟨y,hy⟩)
  exact ⟨j,congrArg Subtype.val (unskip_injective z hj)⟩

#print axioms surj_off

end DensePrime.FinMissingOne
