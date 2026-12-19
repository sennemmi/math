import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Abel

open scoped BigOperators

namespace DensePrime.IncidenceParity

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

def point (a v : V) : ZMod 2 := if a = v then 1 else 0
def edgeInc (left right : E → V) (e : E) (v : V) : ZMod 2 :=
  point (left e) v + point (right e) v

def boundary (left right : E → V) (x : E → ZMod 2) (v : V) : ZMod 2 :=
  ∑ e, x e * edgeInc left right e v

/-- Connectivity by a finite chain of abstract, reversible edges. -/
inductive Reach (left right : E → V) : V → V → Prop
  | refl (v : V) : Reach left right v v
  | edge (e : E) : Reach left right (left e) (right e)
  | reverseEdge (e : E) : Reach left right (right e) (left e)
  | join {a b c : V} : Reach left right a b → Reach left right b c → Reach left right a c

private theorem two_zero (a : ZMod 2) : a + a = 0 := by
  have h : (2 : ZMod 2) = 0 := by decide
  rw [← two_mul, h, zero_mul]

private theorem cancel_middle (a b c : ZMod 2) :
    (a + b) + (b + c) = a + c := by
  calc
    (a + b) + (b + c) = (a + c) + (b + b) := by abel
    _ = a + c := by rw [two_zero, add_zero]

/-- A path contributes only its endpoints to the boundary, even if it repeats edges. -/
theorem reach_boundary {left right : E → V} {a b : V} (h : Reach left right a b) :
    ∃ x : E → ZMod 2, ∀ v, boundary left right x v = point a v + point b v := by
  induction h with
  | refl a =>
    exact ⟨fun _ => 0, fun v => by simp [boundary, two_zero]⟩
  | edge e =>
    refine ⟨fun f => if f = e then 1 else 0, ?_⟩
    intro v
    simp [boundary, ite_mul, edgeInc]
  | reverseEdge e =>
    refine ⟨fun f => if f = e then 1 else 0, ?_⟩
    intro v
    simp [boundary, ite_mul, edgeInc, add_comm]
  | join hab hbc ihab ihbc =>
    obtain ⟨x,hx⟩ := ihab
    obtain ⟨y,hy⟩ := ihbc
    refine ⟨fun e => x e + y e, ?_⟩
    intro v
    change (∑ e, (x e + y e) * edgeInc left right e v) = _
    rw [show (∑ e, (x e + y e) * edgeInc left right e v) =
        boundary left right x v + boundary left right y v by
      simp only [boundary, add_mul, Finset.sum_add_distrib]]
    rw [hx, hy, cancel_middle]

/-- Superpose paths to one root. The root absorbs exactly the total demand. -/
theorem solve_with_root {left right : E → V} (root : V)
    (h : ∀ a, Reach left right a root) (d : V → ZMod 2) :
    ∃ x : E → ZMod 2, ∀ v,
      boundary left right x v = d v + (∑ a, d a) * point root v := by
  classical
  choose s hs using fun a => reach_boundary (h a)
  refine ⟨fun e => ∑ a, d a * s a e, ?_⟩
  intro v
  calc
    boundary left right (fun e => ∑ a, d a * s a e) v =
        ∑ a, ∑ e, d a * s a e * edgeInc left right e v := by
      simp only [boundary, Finset.sum_mul]
      exact Finset.sum_comm
    _ = ∑ a, d a * (point a v + point root v) := by
      apply Finset.sum_congr rfl
      intro a _
      simp only [mul_assoc]
      rw [← Finset.mul_sum]
      exact congrArg (fun z => d a * z) (hs a v)
    _ = d v + (∑ a, d a) * point root v := by
      simp only [mul_add, Finset.sum_add_distrib, Finset.sum_mul]
      congr 1
      simp [point, mul_ite]

theorem solve_off_root {left right : E → V} (root : V)
    (h : ∀ a, Reach left right a root) (d : V → ZMod 2) :
    ∃ x : E → ZMod 2, ∀ v, v ≠ root → boundary left right x v = d v := by
  obtain ⟨x,hx⟩ := solve_with_root root h d
  exact ⟨x, fun v hv => by simpa [point, hv.symm] using hx v⟩

/-- Every boundary has total parity zero. -/
theorem sum_boundary (left right : E → V) (x : E → ZMod 2) :
    (∑ v, boundary left right x v) = 0 := by
  classical
  simp only [boundary]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro e _
  rw [← Finset.mul_sum]
  have he : (∑ v, edgeInc left right e v) = 0 := by
    simp [edgeInc, point, Finset.sum_add_distrib, two_zero]
  rw [he, mul_zero]

/-- On a connected finite incidence graph, the parity condition is necessary
and sufficient when every vertex is constrained. -/
theorem solve_iff_sum_zero {left right : E → V} (root : V)
    (h : ∀ a, Reach left right a root) (d : V → ZMod 2) :
    (∃ x : E → ZMod 2, ∀ v, boundary left right x v = d v) ↔
      (∑ v, d v) = 0 := by
  constructor
  · rintro ⟨x,hx⟩
    simpa only [hx] using sum_boundary left right x
  · intro hd
    obtain ⟨x,hx⟩ := solve_with_root root h d
    exact ⟨x, fun v => by simpa only [hd, zero_mul, add_zero] using hx v⟩

#print axioms reach_boundary
#print axioms solve_off_root
#print axioms solve_iff_sum_zero

end DensePrime.IncidenceParity
