import Mathlib.Algebra.Field.Basic

/-! A rainbow matching after one deletion on each side of a field's
multiplicative table. The explicit equivalence is useful without finiteness. -/

namespace DensePrime

variable {K : Type*} [Field K]

/-- The nonzero elements after deleting a pivot. -/
def OneHole (a : K) := {x : K // x ≠ 0 ∧ x ≠ a}

/-- The forward Möbius map. -/
def holeMobius (a b x : K) : K := -(a * b) / (x - a)

/-- The inverse affine reciprocal map. -/
def holeMobiusInv (a b y : K) : K := a + -(a * b) / y

private theorem mobius_relation (a b : K) {x : K} (hx : x ≠ a) :
    (x - a) * holeMobius a b x = -(a * b) := by
  rw [holeMobius, mul_comm, div_mul_cancel₀ _ (sub_ne_zero.mpr hx)]

private theorem mobius_ne_zero {a b x : K} (ha : a ≠ 0) (hb : b ≠ 0) (hx : x ≠ a) :
    holeMobius a b x ≠ 0 :=
  div_ne_zero (neg_ne_zero.mpr (mul_ne_zero ha hb)) (sub_ne_zero.mpr hx)

private theorem mobius_ne_pivot {a b x : K} (hb : b ≠ 0) (hx0 : x ≠ 0)
    (hxa : x ≠ a) : holeMobius a b x ≠ b := by
  intro he
  have h := mobius_relation a b hxa
  rw [he, sub_mul] at h
  have h' : x * b = -(a * b) + a * b := sub_eq_iff_eq_add.mp h
  exact mul_ne_zero hx0 hb (by simpa using h')

private theorem inverse_relation (a b : K) {y : K} (hy : y ≠ 0) :
    (holeMobiusInv a b y - a) * y = -(a * b) := by
  have h : holeMobiusInv a b y - a = -(a * b) / y := by
    simp [holeMobiusInv]
  rw [h, div_mul_cancel₀ _ hy]

private theorem inverse_ne_zero {a b y : K} (ha : a ≠ 0) (hy : y ≠ 0)
    (hyb : y ≠ b) : holeMobiusInv a b y ≠ 0 := by
  intro hh
  have h : -(a * y) = -(a * b) := by
    simpa [hh] using inverse_relation a b hy
  have h' : a * y = a * b := by
    simpa only [neg_neg] using congrArg (fun z : K => -z) h
  exact hyb (mul_left_cancel₀ ha h')

private theorem inverse_ne_pivot {a b y : K} (ha : a ≠ 0) (hb : b ≠ 0)
    (hy : y ≠ 0) : holeMobiusInv a b y ≠ a := by
  intro hh
  have h : (0 : K) = -(a * b) := by
    simpa [hh] using inverse_relation a b hy
  exact neg_ne_zero.mpr (mul_ne_zero ha hb) h.symm

private theorem eq_of_same_sub {a x y : K} (h : x - a = y - a) : x = y := by
  simpa using congrArg (fun z : K => z + a) h

/-- Match every remaining row with exactly one remaining column. -/
def oneHoleEquiv {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) : OneHole a ≃ OneHole b where
  toFun x := ⟨holeMobius a b x.val,
    mobius_ne_zero ha hb x.property.2, mobius_ne_pivot hb x.property.1 x.property.2⟩
  invFun y := ⟨holeMobiusInv a b y.val,
    inverse_ne_zero ha y.property.1 y.property.2, inverse_ne_pivot ha hb y.property.1⟩
  left_inv x := by
    apply Subtype.ext
    change holeMobiusInv a b (holeMobius a b x.val) = x.val
    let z := holeMobius a b x.val
    have hz : z ≠ 0 := mobius_ne_zero ha hb x.property.2
    apply eq_of_same_sub (a := a)
    apply mul_right_cancel₀ hz
    exact (inverse_relation a b hz).trans (mobius_relation a b x.property.2).symm
  right_inv y := by
    apply Subtype.ext
    change holeMobius a b (holeMobiusInv a b y.val) = y.val
    have hy : holeMobiusInv a b y.val ≠ a := inverse_ne_pivot ha hb y.property.1
    apply mul_left_cancel₀ (sub_ne_zero.mpr hy)
    exact (mobius_relation a b hy).trans (inverse_relation a b y.property.1).symm

/-- The products along the explicit matching are distinct. -/
theorem oneHole_product_injective {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) :
    Function.Injective (fun x : OneHole a => x.val * (oneHoleEquiv ha hb x).val) := by
  intro x y h
  change x.val * holeMobius a b x.val = y.val * holeMobius a b y.val at h
  have hx : x.val * holeMobius a b x.val = -(a * b) + a * holeMobius a b x.val := by
    apply sub_eq_iff_eq_add.mp
    simpa only [sub_mul] using mobius_relation a b x.property.2
  have hy : y.val * holeMobius a b y.val = -(a * b) + a * holeMobius a b y.val := by
    apply sub_eq_iff_eq_add.mp
    simpa only [sub_mul] using mobius_relation a b y.property.2
  have hprod : a * holeMobius a b x.val = a * holeMobius a b y.val :=
    add_left_cancel (hx.symm.trans (h.trans hy))
  apply (oneHoleEquiv ha hb).injective
  exact Subtype.ext (mul_left_cancel₀ ha hprod)

/-- One-hole rainbow perfect matching, in particular for every prime field. -/
theorem oneHole_rainbow {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ e : OneHole a ≃ OneHole b, Function.Injective (fun x => x.val * (e x).val) :=
  ⟨oneHoleEquiv ha hb, oneHole_product_injective ha hb⟩

#print axioms oneHole_rainbow

end DensePrime
