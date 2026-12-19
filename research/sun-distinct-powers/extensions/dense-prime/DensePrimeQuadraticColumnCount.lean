import DensePrimeNormalBoardCounts

/-! Fixed-column collision counting, oriented by the prescribed column. -/
namespace DensePrime.QuadraticColumnCount

open DensePrime.CliqueBoard DensePrime.CliquePermutations
open scoped BigOperators

variable {ι Γ : Type*} [LinearOrder ι] [Fintype ι] [DecidableEq Γ]

def tracePair (q : ι → ι → Γ) (t u : ι) : Finset (ι×ι) :=
  Finset.univ.filter (fun v => q v.2 t=q v.1 u)

@[simp] theorem mem_tracePair {q : ι → ι → Γ} {t u : ι} {v : ι×ι} :
    v∈tracePair q t u ↔ q v.2 t=q v.1 u := by simp [tracePair]

abbrev Other (t : ι) := ↥((Finset.univ : Finset ι).erase t)

private theorem hits {q : ι → ι → Γ} {t : ι} (e : ↥(colLine q t)) :
    t=e.val.val.2.1 ∨ t=e.val.val.2.2 := by
  have h := mem_colLine.mp e.property
  simpa [cols,event] using h

private def toTrace {q : ι → ι → Γ} {t : ι} (e : ↥(colLine q t)) :
    Σ u : Other t, ↥(tracePair q t u.val) :=
  if h : e.val.val.2.1=t then
    ⟨⟨e.val.val.2.2, by simp [← h,Ne.symm e.val.property.2.1]⟩,
      ⟨(e.val.val.1.2,e.val.val.1.1),mem_tracePair.mpr (by simpa only [h] using e.val.property.2.2)⟩⟩
  else
    have h' : e.val.val.2.2=t := ((hits e).resolve_left (fun e => h e.symm)).symm
    ⟨⟨e.val.val.2.1, by simp [h]⟩,
      ⟨(e.val.val.1.1,e.val.val.1.2),
        mem_tracePair.mpr (by simpa only [h'] using e.val.property.2.2.symm)⟩⟩

private def ofTrace {q : ι → ι → Γ} (hr : ∀ i, Function.Injective (q i)) {t : ι}
    (e : Σ u : Other t, ↥(tracePair q t u.val)) : ↥(colLine q t) :=
  have hcol := (Finset.mem_erase.mp e.1.property).1
  have hc := mem_tracePair.mp e.2.property
  have hne : e.2.val.2≠e.2.val.1 := by
    intro h
    rw [h] at hc
    exact hcol ((hr _ hc).symm)
  if h : e.2.val.2<e.2.val.1 then
    ⟨⟨((e.2.val.2,e.2.val.1),(t,e.1.val)),h,Ne.symm hcol,hc⟩,
      mem_colLine.mpr (by simp [cols,event])⟩
  else
    ⟨⟨((e.2.val.1,e.2.val.2),(e.1.val,t)),
      lt_of_le_of_ne (le_of_not_gt h) (Ne.symm hne),hcol,hc.symm⟩,
      mem_colLine.mpr (by simp [cols,event])⟩

def columnEquiv {q : ι → ι → Γ} (t : ι) (hr : ∀ i, Function.Injective (q i)) :
    ↥(colLine q t) ≃ (Σ u : Other t, ↥(tracePair q t u.val)) where
  toFun := toTrace
  invFun := ofTrace hr
  left_inv e := by
    unfold toTrace
    split
    · rename_i h
      simp only [ofTrace,dif_pos e.val.property.1]
      exact Subtype.ext (Subtype.ext (Prod.ext (Prod.eta _) (Prod.ext h.symm rfl)))
    · rename_i h
      have h' : e.val.val.2.2=t := ((hits e).resolve_left (fun he => h he.symm)).symm
      simp only [ofTrace,dif_neg (not_lt_of_ge (le_of_lt e.val.property.1))]
      exact Subtype.ext (Subtype.ext (Prod.ext (Prod.eta _) (Prod.ext rfl h'.symm)))
  right_inv e := by
    obtain ⟨u,v⟩ := e
    unfold ofTrace
    split
    · simp only [toTrace,dif_pos rfl]
      apply Sigma.ext (Subtype.ext rfl)
      exact heq_of_eq (Subtype.ext (Prod.eta _))
    · have hc := (Finset.mem_erase.mp u.property).1
      simp only [toTrace,dif_neg hc] <;> exact Sigma.ext (Subtype.ext rfl) (heq_of_eq (Subtype.ext (Prod.eta _)))

theorem column_count (q : ι → ι → Γ) (t : ι)
    (hr : ∀ i, Function.Injective (q i)) :
    (colLine q t).card =
      ∑ u ∈ (Finset.univ : Finset ι).erase t, (tracePair q t u).card := by
  classical
  have h := Fintype.card_congr (columnEquiv t hr)
  rw [Fintype.card_coe,Fintype.card_sigma] at h
  simp only [Fintype.card_coe] at h
  apply h.trans
  simpa using (Finset.sum_attach ((Finset.univ : Finset ι).erase t) (fun u : ι => (tracePair q t u).card))

#print axioms column_count

end DensePrime.QuadraticColumnCount
