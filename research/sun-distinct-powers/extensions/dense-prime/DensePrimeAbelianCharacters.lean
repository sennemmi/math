import Mathlib

open scoped BigOperators

namespace DensePrime.AbelianCharacters

variable {G H F I A : Type*} [CommGroup G] [CommGroup H] [Field F] [CharZero F]

/-- Translate a finite sum by multiplication to annihilate a nontrivial character. -/
theorem character_sum_zero [Fintype G] (χ : G →* F)
    (hχ : ∃ a : G, χ a ≠ 1) :
    (∑ g : G, χ g) = 0 := by
  obtain ⟨a, ha⟩ := hχ
  let e : G ≃ G :=
    { toFun := fun g => a * g
      invFun := fun g => a⁻¹ * g
      left_inv := fun g => by simp [← mul_assoc]
      right_inv := fun g => by simp [← mul_assoc] }
  have hs := Equiv.sum_comp e χ
  change (∑ g : G, χ (a * g)) = ∑ g : G, χ g at hs
  simp only [map_mul, ← Finset.mul_sum] at hs
  have hzero : (χ a - 1) * (∑ g : G, χ g) = 0 := by
    rw [sub_mul, one_mul, hs, sub_self]
  exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr ha)

/-- Both coordinate directions of the character pairing are multiplicative. -/
structure Pairing where
  eval : H → G →* F
  eval_mul : ∀ (χ ψ : H) (x : G), eval (χ * ψ) x = eval χ x * eval ψ x

namespace Pairing

variable (P : Pairing (G := G) (H := H) (F := F))

def Separates : Prop := ∀ x : G, x ≠ 1 → ∃ χ : H, P.eval χ x ≠ 1

private theorem eval_ne_zero (χ : H) (x : G) : P.eval χ x ≠ 0 := by
  intro h
  have he : P.eval χ x * P.eval χ x⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  rw [h, zero_mul] at he
  exact zero_ne_one he

def dualEval (x : G) : H →* F where
  toFun χ := P.eval χ x
  map_mul' χ ψ := P.eval_mul χ ψ x
  map_one' := by
    have he := P.eval_mul 1 1 x
    rw [one_mul] at he
    have hz : P.eval 1 x ≠ 0 := P.eval_ne_zero 1 x
    apply mul_left_cancel₀ hz
    rw [mul_one, ← he]

/-- Normalized dual orthogonality using an explicitly separating finite pairing. -/
theorem dual_delta [Fintype H] [DecidableEq G] (hsep : P.Separates) (x : G) :
    (∑ χ : H, P.eval χ x) / (Fintype.card H : F) = if x = 1 then 1 else 0 := by
  by_cases hx : x = 1
  · subst x
    have hc : (Fintype.card H : F) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simp [hc]
  · have hn : ∃ χ : H, P.dualEval x χ ≠ 1 := hsep x hx
    have h := character_sum_zero (P.dualEval x) hn
    change (∑ χ : H, P.eval χ x) = 0 at h
    simp [h, hx]

theorem vector_delta [Fintype H] [Fintype I] [DecidableEq G]
    (hsep : P.Separates) (x : I → G) :
    (∏ i : I, (∑ χ : H, P.eval χ (x i)) / (Fintype.card H : F)) =
      if ∀ i, x i = 1 then 1 else 0 := by
  classical
  simp only [P.dual_delta hsep]
  by_cases hx : ∀ i, x i = 1
  · simp [hx]
  · push_neg at hx
    obtain ⟨j, hj⟩ := hx
    have hn : ¬ ∀ i, x i = 1 := fun h => hj (h j)
    rw [if_neg hn]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])

/-- An averaging sample space; for bijections take A to be the type of enumerations. -/
noncomputable def normalized [Fintype I] [Fintype A] (sample : A → I → G) (χ : I → H) : F :=
  (∑ a : A, ∏ i : I, P.eval (χ i) (sample a i)) / (Fintype.card A : F)

/-- Uniformly shifting frequencies multiplies the coefficient by its total-product phase. -/
theorem shift_normalized [Fintype I] [Fintype A]
    (sample : A → I → G) (total : G) (htotal : ∀ a, ∏ i : I, sample a i = total)
    (χ : I → H) (ψ : H) :
    P.normalized sample (fun i => ψ * χ i) =
      P.eval ψ total * P.normalized sample χ := by
  unfold normalized
  simp only [P.eval_mul, Finset.prod_mul_distrib, ← map_prod, htotal, ← Finset.mul_sum, mul_div_assoc]

/-- The same two phases cancel in the balanced triple product with conjugation.
The final hypothesis is the unitary evaluation property of complex characters. -/
theorem balanced_shift {B C : Type*} [Fintype I]
    [Fintype A] [Fintype B] [Fintype C] [StarRing F]
    (f : A → I → G) (g : B → I → G) (h : C → I → G)
    (x y z : G) (hf : ∀ a, ∏ i : I, f a i = x)
    (hg : ∀ b, ∏ i : I, g b i = y)
    (hh : ∀ c, ∏ i : I, h c i = z)
    (hbal : x * y = z) (χ : I → H) (ψ : H)
    (hunit : P.eval ψ z * star (P.eval ψ z) = 1) :
    P.normalized f (fun i => ψ * χ i) * P.normalized g (fun i => ψ * χ i) *
      star (P.normalized h (fun i => ψ * χ i)) =
    P.normalized f χ * P.normalized g χ * star (P.normalized h χ) := by
  rw [P.shift_normalized f x hf, P.shift_normalized g y hg, P.shift_normalized h z hh, star_mul]
  calc
    _ = (P.eval ψ x * P.eval ψ y * star (P.eval ψ z)) *
        (P.normalized f χ * P.normalized g χ * star (P.normalized h χ)) := by ac_rfl
    _ = _ := by rw [← map_mul, hbal, hunit, one_mul]

#print axioms character_sum_zero
#print axioms dual_delta
#print axioms vector_delta
#print axioms shift_normalized
#print axioms balanced_shift

end Pairing

end DensePrime.AbelianCharacters
