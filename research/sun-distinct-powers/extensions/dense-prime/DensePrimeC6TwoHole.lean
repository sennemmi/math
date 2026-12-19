-- Round 7 receipt replay marker: the exact nine translated small cases.
import DensePrimeTwoHolePrimeTransfer
import Mathlib.Data.Fin.VecNotation

/-! The nine normalized two-hole certificates in the cyclic group of order six. -/

namespace DensePrime.C6TwoHole

open DensePrime.PathSlots DensePrime.TwoHoleTransport

private def row (a : Fin 3) : Fin 4 → Nat :=
  ![![2,3,4,5], ![1,3,4,5], ![1,2,4,5]] a

private def col (a b : Fin 3) : Fin 4 → Nat :=
  ![![![2,4,5,3], ![1,3,4,5], ![1,2,4,5]],
    ![![2,3,4,5], ![3,4,5,1], ![1,4,2,5]],
    ![![2,3,4,5], ![1,4,3,5], ![1,4,5,2]]] a b

private theorem row_inj : ∀ a, ∀ i j, row a i = row a j → i = j := by decide
private theorem col_inj : ∀ a b, ∀ i j, col a b i = col a b j → i = j := by decide
private theorem colour_inj : ∀ a b, ∀ i j,
    (row a i + col a b i) % 6 = (row a j + col a b j) % 6 → i = j := by decide
private theorem row_range : ∀ a i, row a i < 6 := by decide
private theorem col_range : ∀ a b i, col a b i < 6 := by decide
private theorem row_cover : ∀ (a : Fin 3) (x : Fin 6),
    (x.val ≠ 0 ∧ x.val ≠ a.val+1) ↔ ∃ i, row a i = x.val := by decide
private theorem col_cover : ∀ (a b : Fin 3) (x : Fin 6),
    (x.val ≠ 0 ∧ x.val ≠ b.val+1) ↔ ∃ i, col a b i = x.val := by decide

theorem normalized (a b : Fin 3) :
    Matching (·+·) (0 : ZMod 6) ((a.val+1 : ℕ) : ZMod 6) 0 ((b.val+1 : ℕ) : ZMod 6) := by
  have h : Rainbow 3 0 (a.val+1) 0 (b.val+1) := by
    apply rainbow_of_index (row a) (col a b) (fun _ _ => row_inj a _ _)
      (fun _ _ => col_inj a b _ _)
    · intro x
      constructor
      · intro hx
        exact (row_cover a ⟨x, hx.1⟩).mp hx.2
      · rintro ⟨i, rfl⟩
        exact ⟨row_range a i, (row_cover a ⟨_, row_range a i⟩).mpr ⟨i, rfl⟩⟩
    · intro x
      constructor
      · intro hx
        exact (col_cover a b ⟨x, hx.1⟩).mp hx.2
      · rintro ⟨i, rfl⟩
        exact ⟨col_range a b i, (col_cover a b ⟨_, col_range a b i⟩).mpr ⟨i, rfl⟩⟩
    · exact fun _ _ => colour_inj a b _ _
  have ha := a.isLt
  have hb := b.isLt
  simpa only [Nat.cast_zero] using
    residue_matching (by decide : 0 < 2*3) (by omega) (by decide : 0 < 2*3) (by omega) h

private def swapComplement {A : Type*} (a b : A) : Complement a b ≃ Complement b a where
  toFun x := ⟨x.val, x.property.symm⟩
  invFun x := ⟨x.val, x.property.symm⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem swapRows {a b d e : ZMod 6}
    (h : Matching (·+·) a b d e) : Matching (·+·) b a d e := by
  obtain ⟨f, hf, hi⟩ := h
  let E := swapComplement b a
  refine ⟨f ∘ E, hf.comp E.bijective, ?_⟩
  intro x y hxy
  exact E.injective (hi hxy)

private theorem swapCols {a b d e : ZMod 6}
    (h : Matching (·+·) a b d e) : Matching (·+·) a b e d := by
  obtain ⟨f, hf, hi⟩ := h
  let E := swapComplement d e
  exact ⟨E ∘ f, E.bijective.comp hf, hi⟩

private theorem smallOrientation : ∀ a b : ZMod 6, a ≠ b →
    (∃ j : Fin 3, ((j.val+1 : ℕ) : ZMod 6)+a=b) ∨
    (∃ j : Fin 3, ((j.val+1 : ℕ) : ZMod 6)+b=a) := by decide

theorem all_two_holes (a b d e : ZMod 6) (hab : a ≠ b) (hde : d ≠ e) :
    Matching (·+·) a b d e := by
  have base (i j : Fin 3) (x y : ZMod 6) :
      Matching (·+·) x (((i.val+1 : ℕ) : ZMod 6)+x) y (((j.val+1 : ℕ) : ZMod 6)+y) := by
    simpa only [zero_add] using translate x y (normalized i j)
  rcases smallOrientation a b hab with ⟨i, hi⟩ | ⟨i, hi⟩ <;>
    rcases smallOrientation d e hde with ⟨j, hj⟩ | ⟨j, hj⟩
  · simpa only [hi, hj] using base i j a d
  · exact swapCols (by simpa only [hi, hj] using base i j a e)
  · exact swapRows (by simpa only [hi, hj] using base i j b d)
  · exact swapRows (swapCols (by simpa only [hi, hj] using base i j b e))

theorem prime_seven [Fact (Nat.Prime 7)] (a b d e : (ZMod 7)ˣ)
    (hab : a ≠ b) (hde : d ≠ e) : Matching (·*·) a b d e := by
  obtain ⟨E, hE⟩ := DensePrime.TwoHolePrimeTransfer.prime_unit_exponents 7
  have hr : E.symm a ≠ E.symm b := fun h => hab (E.symm.injective h)
  have hc : E.symm d ≠ E.symm e := fun h => hde (E.symm.injective h)
  have H := multiplicative_coordinates E hE (all_two_holes _ _ _ _ hr hc)
  simpa only [Equiv.apply_symm_apply] using H

/-- The closed small-prime case needs no external primality instance. -/
theorem prime_seven_unconditional (a b d e : (ZMod 7)ˣ)
    (hab : a ≠ b) (hde : d ≠ e) : Matching (·*·) a b d e := by
  letI : Fact (Nat.Prime 7) := ⟨by decide⟩
  exact prime_seven a b d e hab hde

#print axioms normalized
#print axioms prime_seven_unconditional
#print axioms all_two_holes
#print axioms prime_seven

end DensePrime.C6TwoHole
