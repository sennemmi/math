import DensePrimeNormalBoardLoads
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Finset.Prod

/-! Finite colour-fibre counting by orienting a pair of cells. -/
namespace DensePrime.NormalBoardCounts

open DensePrime.CliqueBoard DensePrime.NormalBoardLoads
open scoped BigOperators

variable {ι Γ : Type*} [LinearOrder ι] [Fintype ι] [DecidableEq Γ]

def ordered (q : ι → ι → Γ) : Type _ :=
  {v : (ι×ι)×(ι×ι) // v.1≠v.2 ∧ q v.1.1 v.1.2=q v.2.1 v.2.2}

instance (q : ι → ι → Γ) : Fintype (ordered q) := by
  unfold ordered
  infer_instance

private theorem ordered_rows_ne {q : ι → ι → Γ}
    (hr : ∀ i, Function.Injective (q i)) (e : ordered q) : e.val.1.1≠e.val.2.1 := by
  intro h
  apply e.property.1
  exact Prod.ext h (hr e.val.2.1 (by simpa only [h] using e.property.2))

private theorem ordered_cols_ne {q : ι → ι → Γ}
    (hc : ∀ j, Function.Injective (fun i => q i j)) (e : ordered q) : e.val.1.2≠e.val.2.2 := by
  intro h
  apply e.property.1
  exact Prod.ext (hc e.val.2.2 (by simpa only [h] using e.property.2)) h

private def fromCollision {q : ι → ι → Γ} (e : Collision q) : Bool → ordered q
  | true =>
    ⟨((e.val.1.2,e.val.2.2),(e.val.1.1,e.val.2.1)),
      fun h => (ne_of_gt e.property.1) (congrArg Prod.fst h),e.property.2.2.symm⟩
  | false =>
    ⟨((e.val.1.1,e.val.2.1),(e.val.1.2,e.val.2.2)),
      fun h => (ne_of_lt e.property.1) (congrArg Prod.fst h),e.property.2.2⟩

/-- Every ordered pair is one actual collision and one orientation bit. -/
def orient {q : ι → ι → Γ} (hr : ∀ i, Function.Injective (q i))
    (hc : ∀ j, Function.Injective (fun i => q i j)) :
    ordered q ≃ Collision q × Bool where
  toFun e :=
    if h : e.val.1.1<e.val.2.1 then
      (⟨((e.val.1.1,e.val.2.1),(e.val.1.2,e.val.2.2)),h,ordered_cols_ne hc e,e.property.2⟩,false)
    else
      (⟨((e.val.2.1,e.val.1.1),(e.val.2.2,e.val.1.2)),
        lt_of_le_of_ne (le_of_not_gt h) (Ne.symm (ordered_rows_ne hr e)),
        Ne.symm (ordered_cols_ne hc e),e.property.2.symm⟩,true)
  invFun p := fromCollision p.1 p.2
  left_inv e := by
    dsimp only
    split <;> apply Subtype.ext <;> rfl
  right_inv p := by
    obtain ⟨e,b⟩ := p
    cases b
    · simp [fromCollision, e.property.1]
    · simp [fromCollision, not_lt_of_ge (le_of_lt e.property.1)]

def cells (q : ι → ι → Γ) (z : Γ) : Finset (ι×ι) :=
  Finset.univ.filter (fun x => q x.1 x.2=z)

private theorem mem_cells {q : ι → ι → Γ} {z : Γ} {x : ι×ι} :
    x∈cells q z ↔ q x.1 x.2=z := by simp [cells]

/-- Ordered equal-coloured pairs are the disjoint union of the off-diagonals
of their colour fibres. -/
def byColour (q : ι → ι → Γ) :
    ordered q ≃ (Σ z : Γ, ↥((cells q z).offDiag)) where
  toFun e := ⟨q e.val.1.1 e.val.1.2,⟨e.val,Finset.mem_offDiag.mpr
    ⟨mem_cells.mpr rfl,mem_cells.mpr e.property.2.symm,e.property.1⟩⟩⟩
  invFun e := ⟨e.2.val, (Finset.mem_offDiag.mp e.2.property).2.2,
    (mem_cells.mp (Finset.mem_offDiag.mp e.2.property).1).trans
    (mem_cells.mp (Finset.mem_offDiag.mp e.2.property).2.1).symm⟩
  left_inv _ := rfl
  right_inv e := by
    rcases e with ⟨z,⟨v,h⟩⟩
    have hz : q v.1.1 v.1.2=z := mem_cells.mp (Finset.mem_offDiag.mp h).1
    subst z
    rfl

theorem colour_energy [Fintype Γ] (q : ι → ι → Γ)
    (hr : ∀ i, Function.Injective (q i))
    (hc : ∀ j, Function.Injective (fun i => q i j)) :
    (∑ z : Γ, (cells q z).card*((cells q z).card-1)) =
      ∑ i : ι, (colLine q i).card := by
  classical
  have h₁ := Fintype.card_congr (orient hr hc)
  rw [Fintype.card_prod, Fintype.card_bool] at h₁
  have h₂ := Fintype.card_congr (byColour q)
  rw [Fintype.card_sigma] at h₂
  simp only [Fintype.card_coe] at h₂
  rw [sum_column_load, Nat.mul_comm 2, ← h₁, h₂]
  simp [Nat.mul_sub]

#print axioms colour_energy

end DensePrime.NormalBoardCounts
