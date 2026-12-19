import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.BigOperators.Pi

open scoped BigOperators
namespace DensePrime.TwoPartitionTU

abbrev Small (a : ℤ) : Prop := a = -1 ∨ a = 0 ∨ a = 1

def SignedColumns {I J : Type*} (A : Matrix I J ℤ) : Prop :=
  (∀ i j, Small (A i j)) ∧
  (∀ j i k, A i j = 1 → A k j = 1 → i = k) ∧
  (∀ j i k, A i j = -1 → A k j = -1 → i = k)

theorem restrict {I J I' J' : Type*} {A : Matrix I J ℤ}
    (h : SignedColumns A) (f : I' → I) (g : J' → J) (hf : Function.Injective f) :
    SignedColumns (A.submatrix f g) :=
  ⟨fun i j => h.1 (f i) (g j),
   fun j i k hi hk => hf (h.2.1 (g j) (f i) (f k) hi hk),
   fun j i k hi hk => hf (h.2.2 (g j) (f i) (f k) hi hk)⟩

private theorem small_mul {a b : ℤ} (ha : Small a) (hb : Small b) : Small (a * b) := by
  rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb <;>
    subst a <;> subst b <;> decide

private theorem small_sign (e : ℕ) : Small ((-1 : ℤ) ^ e) := by
  induction e with
  | zero => exact Or.inr (Or.inr (pow_zero _))
  | succ e ih => rw [pow_succ]; exact small_mul ih (Or.inl rfl)

private theorem det_zero_of_col_sums {n : ℕ} (A : Matrix (Fin (n+1)) (Fin (n+1)) ℤ)
    (hs : ∀ j, ∑ i, A i j = 0) : A.det = 0 := by
  let w : Fin (n+1) → ℤ := ∑ i, (1 : ℤ) • A i
  have hw (j : Fin (n+1)) : w j = 0 := by
    let eval : (Fin (n+1) → ℤ) →+ ℤ :=
      { toFun := fun v => v j
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    have he := map_sum eval (fun i : Fin (n+1) => (1 : ℤ) • (A i : Fin (n+1) → ℤ)) Finset.univ
    change w j = (∑ i : Fin (n+1), ((1 : ℤ) • (A i : Fin (n+1) → ℤ)) j) at he
    exact he.trans (by simpa only [one_smul] using hs j)
  have hz : (A.updateRow 0 w).det = 0 := by
    apply Matrix.det_eq_zero_of_row_eq_zero 0
    intro j
    simpa using hw j
  have hh := Matrix.det_updateRow_sum A 0 (fun _ => (1 : ℤ))
  change (A.updateRow 0 w).det = (1 : ℤ) • A.det at hh
  simpa [hz] using hh.symm

private theorem column_sum_of_both {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (h : SignedColumns A) (j p q : Fin n) (hp : A p j = 1) (hq : A q j = -1) :
    ∑ i, A i j = 0 := by
  classical
  have hpq : p ≠ q := by
    intro e
    subst q
    have he : (1 : ℤ) = -1 := hp.symm.trans hq
    exact (by decide : (1 : ℤ) ≠ -1) he
  calc
    ∑ i, A i j = ∑ i : Fin n, ((if i = p then 1 else 0) - (if i = q then 1 else 0) : ℤ) := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hip : i = p
      · subst i; simp [hp, hpq]
      · by_cases hiq : i = q
        · subst i; simp [hq, hip]
        · have hz : A i j = 0 := by
            rcases h.1 i j with hn | hz | ho
            · exact (hiq (h.2.2 j i q hn hq)).elim
            · exact hz
            · exact (hip (h.2.1 j i p ho hp)).elim
          simp [hip, hiq, hz]
    _ = 0 := by simp [Finset.sum_sub_distrib]

theorem det_small {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (h : SignedColumns A) : Small A.det := by
  classical
  induction n with
  | zero => exact Or.inr (Or.inr (Matrix.det_fin_zero (A := A)))
  | succ n ih =>
    by_cases hs : ∃ j i : Fin (n+1), ∀ k, k ≠ i → A k j = 0
    · obtain ⟨j, i, hi⟩ := hs
      rw [Matrix.det_succ_column A j]
      rw [Finset.sum_eq_single i]
      · apply small_mul (small_mul (small_sign _) (h.1 i j))
        exact ih _ (restrict h i.succAbove j.succAbove Fin.succAbove_right_injective)
      · intro k _ hki
        simp [hi k hki]
      · simp
    · right; left
      apply det_zero_of_col_sums
      intro j
      have hnon : ∃ i, A i j ≠ 0 := by
        apply Classical.byContradiction
        intro hn
        apply hs
        refine ⟨j, 0, fun k _ => ?_⟩
        apply Classical.byContradiction
        intro hk
        exact hn ⟨k, hk⟩
      obtain ⟨i, hi⟩ := hnon
      rcases h.1 i j with hm | hz | hp
      · have hp : ∃ p, A p j = 1 := by
          apply Classical.byContradiction
          intro hn
          apply hs
          refine ⟨j, i, fun k hk => ?_⟩
          rcases h.1 k j with hkm | hkz | hkp
          · exact (hk (h.2.2 j k i hkm hm)).elim
          · exact hkz
          · exact (hn ⟨k, hkp⟩).elim
        obtain ⟨p, hp⟩ := hp
        exact column_sum_of_both h j p i hp hm
      · exact (hi hz).elim
      · have hm : ∃ q, A q j = -1 := by
          apply Classical.byContradiction
          intro hn
          apply hs
          refine ⟨j, i, fun k hk => ?_⟩
          rcases h.1 k j with hkm | hkz | hkp
          · exact (hn ⟨k, hkm⟩).elim
          · exact hkz
          · exact (hk (h.2.1 j k i hkp hp)).elim
        obtain ⟨q, hq⟩ := hm
        exact column_sum_of_both h j i q hp hq

theorem minor_det_small {I J : Type*} {A : Matrix I J ℤ} (h : SignedColumns A)
    {k : ℕ} (f : Fin k → I) (g : Fin k → J) (hf : Function.Injective f) :
    Small (A.submatrix f g).det := det_small _ (restrict h f g hf)

#print axioms det_small
#print axioms minor_det_small

end DensePrime.TwoPartitionTU
