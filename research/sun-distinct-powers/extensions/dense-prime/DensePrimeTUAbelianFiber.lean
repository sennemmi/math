import DensePrimeTwoPartitionTU
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Data.Fintype.BigOperators

/-! A unit signed-incidence minor controls every finite abelian-group fiber.
The pivot columns are written first by using a sum of two finite types. -/

open scoped BigOperators
namespace DensePrime.TUAbelianFiber

open DensePrime.TwoPartitionTU

variable {I J L G : Type*} [AddCommGroup G]

def act [Fintype J] (A : Matrix I J ℤ) (x : J → G) (i : I) : G :=
  ∑ j, A i j • x j

private theorem act_mul [Fintype J] [Fintype L] (A : Matrix I J ℤ) (B : Matrix J L ℤ)
    (x : L → G) : act A (act B x) = act (A*B) x := by
  funext i
  simp only [act, Matrix.mul_apply, Finset.smul_sum, Finset.sum_smul, mul_smul]
  exact Finset.sum_comm

private theorem act_smul_one [Fintype I] [DecidableEq I] (z : ℤ) (x : I → G) :
    act (z • (1 : Matrix I I ℤ)) x = z • x := by
  funext i
  simp [act, Matrix.one_apply, Matrix.smul_apply, mul_ite, ite_smul, eq_comm]

/-- A square minor with determinant ±1 acts injectively over any abelian group. -/
theorem act_injective_of_unit_det [Fintype I] [DecidableEq I] (A : Matrix I I ℤ)
    (h : A.det = -1 ∨ A.det = 1) : Function.Injective (act (G:=G) A) := by
  intro x y heq
  have hh := congrArg (act A.adjugate) heq
  rw [act_mul, act_mul, Matrix.adjugate_mul, act_smul_one, act_smul_one] at hh
  rcases h with hm | hp
  · rw [hm] at hh
    simpa using hh
  · rw [hp] at hh
    simpa using hh

private theorem split_pivot {u v : Nat} (A : Matrix (Fin u) (Fin u ⊕ Fin v) ℤ)
    (x : Fin u ⊕ Fin v → G) (i : Fin u) :
    act A x i = act (A.submatrix id Sum.inl) (fun j => x (Sum.inl j)) i +
      ∑ j : Fin v, A i (Sum.inr j) • x (Sum.inr j) := by
  simp [act, Fintype.sum_sum_type]

/-- Projection to the free columns is an injection on each fiber. -/
theorem fiber_projection_injective {u v : Nat} (A : Matrix (Fin u) (Fin u ⊕ Fin v) ℤ)
    (hs : SignedColumns A) (hn : (A.submatrix id Sum.inl).det ≠ 0) (b : Fin u → G) :
    Function.Injective
      (fun x : {x : Fin u ⊕ Fin v → G // act A x = b} =>
        fun j : Fin v => x.val (Sum.inr j)) := by
  have hu : (A.submatrix id Sum.inl).det = -1 ∨ (A.submatrix id Sum.inl).det = 1 := by
    rcases minor_det_small hs id Sum.inl Function.injective_id with h | h | h
    · exact Or.inl h
    · exact (hn h).elim
    · exact Or.inr h
  intro x y he
  have hfixed (j : Fin v) : x.val (Sum.inr j) = y.val (Sum.inr j) := congrFun he j
  have hpiv : (fun j => x.val (Sum.inl j)) = fun j => y.val (Sum.inl j) := by
    apply act_injective_of_unit_det _ hu
    funext i
    have hi := congrFun (x.property.trans y.property.symm) i
    rw [split_pivot, split_pivot] at hi
    simp only [hfixed] at hi
    exact add_right_cancel hi
  apply Subtype.ext
  funext i
  cases i with
  | inl j => exact congrFun hpiv j
  | inr j => exact hfixed j

/-- Over every finite abelian group, fixing a unit pivot leaves at most
|G|^v solutions, where v counts the unused columns. -/
theorem fiber_card_le [Fintype G] [DecidableEq G] {u v : Nat}
    (A : Matrix (Fin u) (Fin u ⊕ Fin v) ℤ)
    (hs : SignedColumns A) (hn : (A.submatrix id Sum.inl).det ≠ 0) (b : Fin u → G) :
    Fintype.card {x : Fin u ⊕ Fin v → G // act A x = b} ≤ (Fintype.card G)^v := by
  have hc := Fintype.card_le_of_injective _
    (fiber_projection_injective A hs hn b)
  simpa using hc

#print axioms act_injective_of_unit_det
#print axioms fiber_card_le

end DensePrime.TUAbelianFiber
