import DensePrimeNormalBoardCounts

/-! At a fixed row a collision has exactly one endpoint on that row. -/
namespace DensePrime.NormalBoardRowCounts

open DensePrime.CliqueBoard DensePrime.CliquePermutations
open DensePrime.NormalBoardCounts
open scoped BigOperators

variable {ι Γ : Type*} [LinearOrder ι] [Fintype ι] [DecidableEq Γ]

private theorem mem_cell {q : ι → ι → Γ} {z : Γ} {p : ι×ι} :
    p∈cells q z ↔ q p.1 p.2=z := by simp [cells]

abbrev Mates (q : ι → ι → Γ) (r j : ι) :=
  ↥((cells q (q r j)).erase (r,j))

private theorem row_hits {q : ι → ι → Γ} {r : ι} (e : ↥(rowLine q r)) :
    r=e.val.val.1.1 ∨ r=e.val.val.1.2 := by
  have h := mem_rowLine.mp e.property
  simpa [rows,event] using h

private def mateOf {q : ι → ι → Γ} {r : ι} (e : ↥(rowLine q r)) :
    Σ j : ι, Mates q r j :=
  if h : e.val.val.1.1=r then
    ⟨e.val.val.2.1,⟨(e.val.val.1.2,e.val.val.2.2),Finset.mem_erase.mpr
      ⟨fun he => (ne_of_gt e.val.property.1) ((congrArg Prod.fst he).trans h.symm),
      mem_cell.mpr (by simpa only [h] using e.val.property.2.2.symm)⟩⟩⟩
  else
    have h' : e.val.val.1.2=r :=
      ((row_hits e).resolve_left (fun he => h he.symm)).symm
    ⟨e.val.val.2.2,⟨(e.val.val.1.1,e.val.val.2.1),Finset.mem_erase.mpr
      ⟨fun he => (ne_of_lt e.val.property.1) ((congrArg Prod.fst he).trans h'.symm),
      mem_cell.mpr (by simpa only [h'] using e.val.property.2.2)⟩⟩⟩

private theorem mate_rows_ne {q : ι → ι → Γ} (hr : ∀ i, Function.Injective (q i))
    {r j : ι} (x : Mates q r j) : x.val.1≠r := by
  have hp := Finset.mem_erase.mp x.property
  intro he
  apply hp.1
  exact Prod.ext he (hr r (by have hc := mem_cell.mp hp.2; rwa [he] at hc))

private theorem mate_cols_ne {q : ι → ι → Γ}
    (hc : ∀ j, Function.Injective (fun i => q i j))
    {r j : ι} (x : Mates q r j) : x.val.2≠j := by
  have hp := Finset.mem_erase.mp x.property
  intro he
  apply hp.1
  exact Prod.ext (hc j (by have h := mem_cell.mp hp.2; rwa [he] at h)) he

private def ofMate {q : ι → ι → Γ} {r : ι} (hr : ∀ i, Function.Injective (q i))
    (hc : ∀ j, Function.Injective (fun i => q i j))
    (d : Σ j : ι, Mates q r j) : ↥(rowLine q r) :=
  if hl : r<d.2.val.1 then
    ⟨⟨((r,d.2.val.1),(d.1,d.2.val.2)),hl,Ne.symm (mate_cols_ne hc d.2),
      (mem_cell.mp (Finset.mem_erase.mp d.2.property).2).symm⟩,
      mem_rowLine.mpr (by simp [rows,event])⟩
  else
    ⟨⟨((d.2.val.1,r),(d.2.val.2,d.1)),
      lt_of_le_of_ne (le_of_not_gt hl) (mate_rows_ne hr d.2),mate_cols_ne hc d.2,
      mem_cell.mp (Finset.mem_erase.mp d.2.property).2⟩,
      mem_rowLine.mpr (by simp [rows,event])⟩

/-- A collision touching r is specified by its unique column in row r and
the other equal-coloured cell, distinct from that first cell. -/
def rowEquiv {q : ι → ι → Γ} (r : ι) (hr : ∀ i, Function.Injective (q i))
    (hc : ∀ j, Function.Injective (fun i => q i j)) :
    ↥(rowLine q r) ≃ (Σ j : ι, Mates q r j) where
  toFun := mateOf
  invFun := ofMate hr hc
  left_inv e := by
    unfold mateOf
    split
    · rename_i h
      have hl : r<e.val.val.1.2 := by simpa only [h] using e.val.property.1
      simp only [ofMate,dif_pos hl]
      exact Subtype.ext (Subtype.ext (Prod.ext (Prod.ext h.symm rfl) (Prod.eta _)))
    · rename_i h
      have he : e.val.val.1.2=r :=
        ((row_hits e).resolve_left (fun he => h he.symm)).symm
      have hl : ¬r<e.val.val.1.1 := by simpa only [he] using (not_lt_of_ge (le_of_lt e.val.property.1))
      simp only [ofMate,dif_neg hl]
      exact Subtype.ext (Subtype.ext (Prod.ext (Prod.ext rfl he.symm) (Prod.eta _)))
  right_inv d := by
    obtain ⟨j,x⟩ := d
    unfold ofMate
    split
    · simp only [mateOf,dif_pos rfl]
      apply Sigma.ext rfl
      exact heq_of_eq (Subtype.ext (Prod.eta _))
    · have hx := mate_rows_ne hr x
      simp only [mateOf,dif_neg hx] <;> exact Sigma.ext rfl (heq_of_eq (Subtype.ext (Prod.eta _)))

theorem row_count (q : ι → ι → Γ) (r : ι)
    (hr : ∀ i, Function.Injective (q i))
    (hc : ∀ j, Function.Injective (fun i => q i j)) :
    (rowLine q r).card = ∑ j : ι, ((cells q (q r j)).card-1) := by
  classical
  have h := Fintype.card_congr (rowEquiv r hr hc)
  rw [Fintype.card_coe,Fintype.card_sigma] at h
  rw [h]
  apply Finset.sum_congr rfl
  intro j _
  have H : (r,j)∈cells q (q r j) := mem_cell.mpr rfl
  simpa only [Mates,Fintype.card_coe] using (Finset.card_erase_of_mem H)

#print axioms row_count

end DensePrime.NormalBoardRowCounts
