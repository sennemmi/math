import DensePrimePathBitBalance
import Mathlib.Tactic.Ring

/-! Two-segment balance by switches of whole colour pairs or free singletons. -/
namespace DensePrime.EvenPairBalance

open DensePrime.PathBitBalance
open scoped BigOperators

def Valid (P : Nat → Nat → Prop) (e : Nat) (f : Nat → ZMod 2) : Prop :=
  f e = 0 ∧ ∀ i j, P i j → f i + f j = 1

def Switch (P : Nat → Nat → Prop) (e : Nat) (p : Nat → ZMod 2) : Prop :=
  p e = 0 ∧ ∀ i j, P i j → p i = p j

private theorem seg_add (a b : Nat) (x y : Nat → ZMod 2) :
    segment a b (fun i => x i+y i) = segment a b x + segment a b y := by
  simp only [segment, Finset.sum_add_distrib]

private theorem seg_mul (a b : Nat) (u : ZMod 2) (x : Nat → ZMod 2) :
    segment a b (fun i => u*x i) = u*segment a b x := by
  simp only [segment, Finset.mul_sum]

private theorem seg_atom (a b k : Nat) :
    segment a b (atom k) = if a≤k ∧ k<b then 1 else 0 := by
  classical
  simp [segment,atom]

private theorem add_self_zero (u : ZMod 2) : u+u=0 := by
  rw [← two_mul, show (2:ZMod 2)=0 by decide, zero_mul]

private theorem flip_one {P : Nat → Nat → Prop} {e : Nat} {f p : Nat → ZMod 2}
    (hf : Valid P e f) (hp : Switch P e p) (u : ZMod 2) :
    Valid P e (fun i => f i+u*p i) := by
  refine ⟨by simp [hf.1,hp.1], ?_⟩
  intro i j h
  change (f i+u*p i)+(f j+u*p j)=1
  calc
    _ = (f i+f j)+(u*p i+u*p j) := by ring
    _ = 1 := by rw [hf.2 i j h, hp.2 i j h,add_self_zero,add_zero]

/-- A free singleton, different from the pinned seam, is a valid switch. -/
theorem free_atom {P : Nat → Nat → Prop} {e k : Nat} (hk : k≠e)
    (hfree : ∀ i j, P i j → i≠k ∧ j≠k) :
    Switch P e (atom k) := by
  refine ⟨by simp [atom,Ne.symm hk], ?_⟩
  intro i j h
  obtain ⟨hi,hj⟩ := hfree i j h
  simp [atom,hi,hj]

/-- An entire pair can be flipped. The incidence hypothesis is automatic
when the relation records a disjoint family of unordered pairs. -/
theorem pair_atom {P : Nat → Nat → Prop} {e k l : Nat} (hk : k≠e) (hl : l≠e)
    (hkl : k≠l)
    (hisol : ∀ i j, P i j →
      (i=k ∧ j=l) ∨ (i=l ∧ j=k) ∨
        ((i≠k ∧ i≠l) ∧ (j≠k ∧ j≠l))) :
    Switch P e (fun i => atom k i+atom l i) := by
  refine ⟨by simp [atom,Ne.symm hk,Ne.symm hl], ?_⟩
  intro i j hij
  rcases hisol i j hij with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨⟨h₁,h₂⟩,h₃,h₄⟩
  · simp [atom,hkl,Ne.symm hkl]
  · simp [atom,hkl,Ne.symm hkl]
  · simp [atom,h₁,h₂,h₃,h₄]

/-- Abstract two switches with explicitly solved parity increments. -/
theorem solve_switches {P : Nat → Nat → Prop} {e c L : Nat}
    {f p q : Nat → ZMod 2} (hf : Valid P e f) (hp : Switch P e p)
    (hq : Switch P e q) (left right u v : ZMod 2)
    (h₁ : segment 0 c f + u*segment 0 c p + v*segment 0 c q = left)
    (h₂ : segment c L f + u*segment c L p + v*segment c L q = right) :
    ∃ z : Nat → ZMod 2, Valid P e z ∧ segment 0 c z=left ∧ segment c L z=right := by
  refine ⟨fun i => f i+u*p i+v*q i, flip_one (flip_one hf hp u) hq v, ?_, ?_⟩
  · simpa only [seg_add,seg_mul] using h₁
  · simpa only [seg_add,seg_mul] using h₂

/-- A crossing pair plus an arbitrary free singleton pays both parities. -/
theorem crossing_and_singleton {P : Nat → Nat → Prop} {e c L k l t : Nat}
    {f : Nat → ZMod 2} (hf : Valid P e f)
    (hp : Switch P e (fun i => atom k i+atom l i))
    (ht : Switch P e (atom t))
    (hk : k<c) (hl : c≤l) (hL : l<L) (htL : t<L) (left right : ZMod 2) :
    ∃ z : Nat → ZMod 2, Valid P e z ∧ segment 0 c z=left ∧ segment c L z=right := by
  let a := left - segment 0 c f
  let b := right - segment c L f
  have hpl : segment 0 c (fun i => atom k i+atom l i)=1 := by
    simp [seg_add,seg_atom,hk,not_lt.mpr hl]
  have hpr : segment c L (fun i => atom k i+atom l i)=1 := by
    simp [seg_add,seg_atom,not_le.mpr hk,hl,hL]
  by_cases h : t<c
  · refine solve_switches hf hp ht left right b (a-b) ?_ ?_
    · simp only [hpl,seg_atom,Nat.zero_le,true_and,h,if_true,mul_one]
      dsimp [a,b]; ring
    · simp only [hpr,seg_atom,not_le.mpr h,false_and,if_false,mul_one,mul_zero,add_zero]
      dsimp [b]; ring
  · refine solve_switches hf hp ht left right a (b-a) ?_ ?_
    · simp only [hpl,seg_atom,Nat.zero_le,true_and,h,if_false,mul_one,mul_zero,add_zero]
      dsimp [a]; ring
    · simp only [hpr,seg_atom,le_of_not_gt h,htL,and_self,if_true,mul_one]
      dsimp [a,b]; ring

/-- One free singleton on each side gives independent switches. -/
theorem two_singletons {P : Nat → Nat → Prop} {e c L k l : Nat}
    {f : Nat → ZMod 2} (hf : Valid P e f)
    (hp : Switch P e (atom k)) (hq : Switch P e (atom l))
    (hk : k<c) (hl : c≤l) (hL : l<L) (left right : ZMod 2) :
    ∃ z : Nat → ZMod 2, Valid P e z ∧ segment 0 c z=left ∧ segment c L z=right := by
  refine solve_switches hf hp hq left right (left-segment 0 c f) (right-segment c L f) ?_ ?_
  · simp only [seg_atom,Nat.zero_le,true_and,hk,not_lt.mpr hl,if_true,if_false,
      mul_one,mul_zero,add_zero]
    ring
  · simp only [seg_atom,not_le.mpr hk,false_and,hl,hL,and_self,if_true,if_false,
      mul_one,mul_zero,add_zero]
    ring

/-- A crossing pair alone achieves both demands if their total agrees with
the baseline. No hypothesis about the absence of free singletons is needed. -/
theorem crossing_compatible {P : Nat → Nat → Prop} {e c L k l : Nat}
    {f : Nat → ZMod 2} (hf : Valid P e f)
    (hp : Switch P e (fun i => atom k i+atom l i))
    (hk : k<c) (hl : c≤l) (hL : l<L) (left right : ZMod 2)
    (hcompat : left+right = segment 0 c f+segment c L f) :
    ∃ z : Nat → ZMod 2, Valid P e z ∧ segment 0 c z=left ∧ segment c L z=right := by
  let p : Nat → ZMod 2 := fun i => atom k i+atom l i
  let u := left-segment 0 c f
  refine ⟨fun i => f i+u*p i, flip_one hf hp u, ?_, ?_⟩
  · simp only [seg_add,seg_mul,p,seg_atom,Nat.zero_le,true_and,hk,not_lt.mpr hl,
      if_true,if_false,add_zero,mul_one]
    dsimp [u]; ring
  · simp only [seg_add,seg_mul,p,seg_atom,not_le.mpr hk,false_and,hl,hL,and_self,
      if_true,if_false,zero_add,mul_one]
    have hsum : left+left=0 := add_self_zero left
    have hf₀ : segment 0 c f + segment 0 c f=0 := add_self_zero _
    calc
      segment c L f + u = (segment 0 c f+segment c L f)+left -
          (segment 0 c f+segment 0 c f) := by dsimp [u]; ring
      _ = right := by rw [← hcompat,hf₀,sub_zero]; rw [add_comm left right,add_assoc,hsum,add_zero]

#print axioms crossing_and_singleton
#print axioms two_singletons
#print axioms crossing_compatible

end DensePrime.EvenPairBalance
