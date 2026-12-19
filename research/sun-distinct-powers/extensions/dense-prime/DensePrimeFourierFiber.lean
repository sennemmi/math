import Mathlib.Algebra.Group.Equiv.Basic
import Mathlib.Algebra.Group.Hom.Basic

/-! Independent algebra for the Fourier fiber estimates.
The quotient equivalence below captures the modular-kernel injection.
It does not identify the index of an integer lattice or construct a unit minor. -/

namespace DensePrime.FourierFiber

section Modular

variable {L M : Type*} [AddCommGroup L] [AddCommGroup M]

/-- Changing the representative by a multiple of the modulus changes the
lifted value by an element in the image lattice. -/
theorem lift_representative (T : L →+ M) {n : ℕ} {x z : L} {u : M}
    (hx : T x = n • u) : T (x + n • z) = n • (u + T z) := by
  rw [map_add, map_nsmul, hx, nsmul_add]

/-- The injective direction of the quotient-kernel map
$x \mapsto Tx/n$ modulo the image lattice. -/
theorem lift_congr_of_range (T : L →+ M) (hT : Function.Injective T)
    {n : ℕ} {x y z : L} {u v : M} (hx : T x = n • u) (hy : T y = n • v)
    (hz : u - v = T z) : x - y = n • z := by
  apply hT
  calc
    T (x - y) = T x - T y := map_sub T x y
    _ = n • u - n • v := by rw [hx, hy]
    _ = n • (u - v) := (nsmul_sub u v n).symm
    _ = T (n • z) := by rw [hz, map_nsmul]

/-- For a torsion-free target and nonzero modulus, the two congruence
relations on lifted solutions are equivalent. -/
theorem lift_congr_iff (T : L →+ M) (hT : Function.Injective T)
    {n : ℕ} (hn : Function.Injective (fun u : M => n • u))
    {x y : L} {u v : M} (hx : T x = n • u) (hy : T y = n • v) :
    (∃ z : L, x - y = n • z) ↔ ∃ z : L, u - v = T z := by
  constructor
  · rintro ⟨z, hz⟩
    refine ⟨z, hn ?_⟩
    calc
      n • (u - v) = n • u - n • v := nsmul_sub u v n
      _ = T x - T y := by rw [hx, hy]
      _ = T (x - y) := (map_sub T x y).symm
      _ = n • T z := by rw [hz, map_nsmul]
  · rintro ⟨z, hz⟩
    exact ⟨z, lift_congr_of_range T hT hx hy hz⟩

end Modular

section Unit

variable {L M : Type*} [AddCommGroup L] [AddCommGroup M]

/-- After a unit minor provides an invertible coordinate operator, every
assignment to the remaining coordinates determines exactly one solution. -/
def unitFiberEquiv {V : Type*} (A : V → M) (B : L ≃+ M) (z : M) :
    {x : V × L // A x.1 + B x.2 = z} ≃ V where
  toFun x := x.val.1
  invFun v := ⟨(v, B.symm (z - A v)), by rw [B.apply_symm_apply, add_comm, sub_add_cancel]⟩
  left_inv x := by
    apply Subtype.ext
    change (x.val.1, B.symm (z - A x.val.1)) = x.val
    refine Prod.ext rfl ?_
    apply B.injective
    have h : A x.val.1 + B x.val.2 = z := x.property
    change B (B.symm (z - A x.val.1)) = B x.val.2
    rw [B.apply_symm_apply]
    exact sub_eq_iff_eq_add.mpr (h.symm.trans (add_comm _ _))
  right_inv _ := rfl

end Unit

#print axioms lift_congr_iff
#print axioms unitFiberEquiv

end DensePrime.FourierFiber
