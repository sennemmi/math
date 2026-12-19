import DensePrimeTriangleIncidence
import Mathlib.Data.Nat.ModEq

/-! When there is no singleton colour the finite triangle graph has no
free root. Exactly one high-bit parity condition remains on a connected
graph. A separate packing lemma recognizes it from ordinary mod-2h sums. -/
namespace DensePrime.TriangleClosedIncidence

open DensePrime.IncidenceParity DensePrime.LiftRealization DensePrime.BinaryCarry
open scoped BigOperators

variable {ι R : Type*} [Fintype ι] [Fintype R] [DecidableEq ι] [DecidableEq R]

def left (e : ι × Fin 3) : ι ⊕ R := .inl e.1

def right (resources : ι × Fin 3 → R) (e : ι × Fin 3) : ι ⊕ R := .inr (resources e)

theorem boundary_triangle (resources : ι × Fin 3 → R)
    (x : ι × Fin 3 → ZMod 2) (i : ι) :
    boundary left (right resources) x (.inl i) = x (i,0)+x (i,1)+x (i,2) := by
  classical
  have he (e : ι × Fin 3) : edgeInc left (right resources) e (Sum.inl i) =
      (if e.1=i then 1 else 0 : ZMod 2) := by
    simp [edgeInc,point,left,right]
  simp only [boundary,he,mul_ite,mul_one,mul_zero,Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  simp [Fin.sum_univ_succ,add_assoc,add_left_comm]
  abel

theorem boundary_resource (resources : ι × Fin 3 → R)
    (x : ι × Fin 3 → ZMod 2) (v : R) :
    boundary left (right resources) x (.inr v) = ∑ e, if resources e=v then x e else 0 := by
  classical
  apply Finset.sum_congr rfl
  intro e _
  simp [edgeInc,point,left,right,mul_ite]

/-- The exact necessary and sufficient bit condition in the fully
constrained case. No extra combinatorial premise is hidden in the parity. -/
theorem solve_closed (resources : ι × Fin 3 → R) (root : ι ⊕ R)
    (h : ∀ a, Reach left (right resources) a root) (t : ι → ZMod 2) (r : R → ZMod 2) :
    (∃ b : ι × Fin 3 → Bool,
      (∀ i, bitVal (b (i,0))+bitVal (b (i,1))+bitVal (b (i,2))=t i) ∧
      (∀ v, (∑ e, if resources e=v then bitVal (b e) else 0)=r v)) ↔
    (∑ i, t i)+(∑ v, r v)=0 := by
  classical
  let D : ι ⊕ R → ZMod 2 := Sum.elim t r
  have hsum : (∑ u, D u)=(∑ i, t i)+(∑ v, r v) := by
    rw [Fintype.sum_sum_type]
    rfl
  constructor
  · rintro ⟨b,hb,hc⟩
    have he : ∃ x, ∀ u, boundary left (right resources) x u=D u := by
      refine ⟨fun e => bitVal (b e),?_⟩
      rintro (i | v)
      · rw [boundary_triangle]; exact hb i
      · rw [boundary_resource]; exact hc v
    exact hsum.symm.trans ((solve_iff_sum_zero root h D).mp he)
  · intro hh
    obtain ⟨x,hx⟩ := (solve_iff_sum_zero root h D).mpr (hsum.trans hh)
    have hs : ∀ a : ZMod 2, bitVal false=a ∨ bitVal true=a := by decide
    have hs' (e : ι × Fin 3) : ∃ b : Bool, bitVal b=x e :=
      (hs (x e)).elim (fun q => ⟨false,q⟩) (fun q => ⟨true,q⟩)
    choose b hb using hs'
    refine ⟨b,?_,?_⟩
    · intro i
      simpa only [hb,boundary_triangle,D,Sum.elim_inl] using hx (.inl i)
    · intro v
      simpa only [hb,boundary_resource,D,Sum.elim_inr] using hx (.inr v)

def naturalBit (b : Bool) : Nat := if b then 1 else 0

/-- Total of the exact projected carries over all triangles. -/
theorem sum_carries (h : Nat) (r c : ι → Nat) (hr : ∀ e, r e<h) (hc : ∀ e, c e<h) :
    (∑ e, r e)+(∑ e, c e) =
      (∑ e, base h (r e) (c e))+h*(∑ e, naturalBit (carry h (r e) (c e))) := by
  rw [←Finset.sum_add_distrib,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  have ha := hr e
  have hb := hc e
  by_cases hsum : h≤r e+c e <;> simp [naturalBit,carry,base,hsum] <;> omega

/-- Integer sum conservation modulo 2h is exactly the total bit
constraint once the low residues and their carry sums are known. -/
theorem checksum_from_packed_sums {h Lr Lc Lz Hr Hc Hz Cy : Nat} (hh : 0<h)
    (hlow : Lr+Lc=Lz+h*Cy)
    (hmod : Nat.ModEq (2*h) ((Lr+h*Hr)+(Lc+h*Hc)) (Lz+h*Hz)) :
    Nat.ModEq 2 (Cy+Hr+Hc) Hz := by
  have h₀ : (Lr+h*Hr)+(Lc+h*Hc)=Lz+h*(Cy+Hr+Hc) := by
    rw [Nat.mul_add,Nat.mul_add]
    omega
  rw [h₀] at hmod
  have ht : Nat.ModEq (h*2) (h*(Cy+Hr+Hc)) (h*Hz) := by
    rw [Nat.mul_comm h 2]
    exact Nat.ModEq.add_left_cancel' Lz hmod
  exact Nat.ModEq.mul_left_cancel' (by omega : h≠0) ht

#print axioms solve_closed
#print axioms sum_carries
#print axioms checksum_from_packed_sums

end DensePrime.TriangleClosedIncidence
