import Mathlib.Data.Fintype.Perm
import Mathlib.SetTheory.Cardinal.Finite

/-! Exact counts for prescribed agreement of permutations. -/

namespace DensePrime.PermutationMoments

variable {ι : Type*} [DecidableEq ι]

/-- Postcompose by the inverse of the reference permutation. -/
def normalize (s : Finset ι) (p : Equiv.Perm ι) :
    {q : Equiv.Perm ι // ∀ i ∈ s, q i = p i} ≃
      {q : Equiv.Perm ι // ∀ i ∈ s, q i = i} where
  toFun q := ⟨q.val.trans p.symm, fun i hi => by
    change p.symm (q.val i) = i
    rw [q.property i hi, p.symm_apply_apply]⟩
  invFun q := ⟨q.val.trans p, fun i hi => by
    change p (q.val i) = p i
    rw [q.property i hi]⟩
  left_inv q := Subtype.ext (Equiv.ext (fun i => p.apply_symm_apply (q.val i)))
  right_inv q := Subtype.ext (Equiv.ext (fun i => p.symm_apply_apply (q.val i)))

/-- Restrict a permutation fixing the marked points to their complement. -/
def restrict (s : Finset ι)
    (q : {q : Equiv.Perm ι // ∀ i ∈ s, q i = i}) :
    Equiv.Perm {i : ι // i ∉ s} where
  toFun i := ⟨q.val i, fun h => i.property
    (q.val.injective (q.property (q.val i) h).symm ▸ h)⟩
  invFun i := ⟨q.val.symm i, fun h => i.property (by
    have e : q.val (q.val.symm i) = q.val.symm i := q.property _ h
    rw [q.val.apply_symm_apply] at e
    exact e.symm ▸ h)⟩
  left_inv i := Subtype.ext (q.val.symm_apply_apply i)
  right_inv i := Subtype.ext (q.val.apply_symm_apply i)

/-- Extend by the identity on the marked points. -/
def extend (s : Finset ι) (q : Equiv.Perm {i : ι // i ∉ s}) :
    {q : Equiv.Perm ι // ∀ i ∈ s, q i = i} :=
  ⟨{ toFun := fun i => if h : i ∈ s then i else (q ⟨i, h⟩).val
     invFun := fun i => if h : i ∈ s then i else (q.symm ⟨i, h⟩).val
     left_inv := fun i => by
       by_cases h : i ∈ s
       · simp [h]
       · simp only [dif_neg h, dif_neg (q ⟨i, h⟩).property]
         exact congrArg Subtype.val (q.symm_apply_apply ⟨i, h⟩)
     right_inv := fun i => by
       by_cases h : i ∈ s
       · simp [h]
       · simp only [dif_neg h, dif_neg (q.symm ⟨i, h⟩).property]
         exact congrArg Subtype.val (q.apply_symm_apply ⟨i, h⟩) },
   fun i hi => by
     change (if h : i ∈ s then i else (q ⟨i, h⟩).val) = i
     rw [dif_pos hi]⟩

def fixingEquiv (s : Finset ι) :
    {q : Equiv.Perm ι // ∀ i ∈ s, q i = i} ≃ Equiv.Perm {i : ι // i ∉ s} where
  toFun := restrict s
  invFun := extend s
  left_inv q := by
    apply Subtype.ext
    apply Equiv.ext
    intro i
    by_cases hi : i ∈ s
    · change (if h : i ∈ s then i else _) = q.val i
      rw [dif_pos hi, q.property i hi]
    · change (if h : i ∈ s then i else _) = q.val i
      rw [dif_neg hi]
      rfl
  right_inv q := by
    apply Equiv.ext
    intro i
    apply Subtype.ext
    change (if h : (i : ι) ∈ s then (i : ι) else _) = (q i).val
    rw [dif_neg i.property]

theorem card_agree [Fintype ι] (s : Finset ι) (p : Equiv.Perm ι) :
    Nat.card {q : Equiv.Perm ι // ∀ i ∈ s, q i = p i} =
      (Fintype.card ι - s.card).factorial := by
  have hc : Fintype.card {i : ι // i ∉ s} = Fintype.card ι - s.card := by
    let e : {i : ι // i ∉ s} ≃ ↥sᶜ :=
      { toFun := fun i => ⟨i, Finset.mem_compl.mpr i.property⟩
        invFun := fun i => ⟨i, Finset.mem_compl.mp i.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Fintype.card_congr e, Fintype.card_coe, Finset.card_compl]
  rw [Nat.card_congr ((normalize s p).trans (fixingEquiv s)),
    Nat.card_eq_fintype_card, Fintype.card_perm, hc]

#print axioms DensePrime.PermutationMoments.card_agree

end DensePrime.PermutationMoments
