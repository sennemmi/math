import DensePrimeIncidenceParity
import DensePrimeLiftRealization
import Mathlib.Algebra.BigOperators.Fin

open scoped BigOperators

namespace DensePrime.TriangleIncidence

open IncidenceParity LiftRealization

variable {ι R : Type*} [Fintype ι] [Fintype R] [DecidableEq ι] [DecidableEq R]

def left (e : ι × Fin 3) : Option (ι ⊕ R) := some (Sum.inl e.1)

def right (resources : ι × Fin 3 → Option R) (e : ι × Fin 3) :
    Option (ι ⊕ R) :=
  (resources e).map Sum.inr

def demand (t : ι → ZMod 2) (r : R → ZMod 2) : Option (ι ⊕ R) → ZMod 2
  | none => 0
  | some (.inl i) => t i
  | some (.inr v) => r v

theorem boundary_triangle (resources : ι × Fin 3 → Option R)
    (x : ι × Fin 3 → ZMod 2) (i : ι) :
    boundary left (right resources) x (some (Sum.inl i)) =
      x (i, 0) + x (i, 1) + x (i, 2) := by
  classical
  have h (e : ι × Fin 3) :
      edgeInc left (right resources) e (some (Sum.inl i)) =
        (if e.1 = i then 1 else 0 : ZMod 2) := by
    cases hr : resources e <;> simp [edgeInc, point, left, right, hr]
  simp only [boundary, h, mul_ite, mul_one, mul_zero, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  simp [Fin.sum_univ_succ, add_assoc, add_left_comm]
  abel

theorem boundary_resource (resources : ι × Fin 3 → Option R)
    (x : ι × Fin 3 → ZMod 2) (v : R) :
    boundary left (right resources) x (some (Sum.inr v)) =
      ∑ e, if resources e = some v then x e else 0 := by
  classical
  apply Finset.sum_congr rfl
  intro e _
  cases hr : resources e <;> simp [edgeInc, point, left, right, hr, mul_ite]

private theorem bitVal_surjective : Function.Surjective bitVal := by
  intro z
  have h : ∀ w : ZMod 2, bitVal false = w ∨ bitVal true = w := by decide
  exact (h z).elim (fun hz => ⟨false, hz⟩) (fun hz => ⟨true, hz⟩)

theorem solve_open (resources : ι × Fin 3 → Option R)
    (h : ∀ a, Reach left (right resources) a none)
    (t : ι → ZMod 2) (r : R → ZMod 2) :
    ∃ b : ι × Fin 3 → Bool,
      (∀ i, bitVal (b (i, 0)) + bitVal (b (i, 1)) + bitVal (b (i, 2)) = t i) ∧
      (∀ v, (∑ e, if resources e = some v then bitVal (b e) else 0) = r v) := by
  classical
  obtain ⟨x, hx⟩ := solve_off_root none h (demand t r)
  choose b hb using fun e => bitVal_surjective (x e)
  refine ⟨b, ?_, ?_⟩
  · intro i
    simpa only [hb, demand, boundary_triangle] using
      hx (some (Sum.inl i)) (by simp)
  · intro v
    simpa only [hb, demand, boundary_resource] using
      hx (some (Sum.inr v)) (by simp)

#print axioms boundary_triangle
#print axioms boundary_resource
#print axioms solve_open

end DensePrime.TriangleIncidence
