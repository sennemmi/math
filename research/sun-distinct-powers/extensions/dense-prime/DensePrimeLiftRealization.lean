import DensePrimeLiftInterface
import Mathlib.Data.ZMod.Basic

/-! Turn the equations from a triangle/resource incidence assignment into the
hypotheses of the existing binary lift theorem. Slot multiplicity is given
as explicit zero, singleton, or double cases. -/

namespace DensePrime.LiftRealization

def bitVal (b : Bool) : ZMod 2 := if b then 1 else 0

theorem bit_parity_distinct (a b : Bool) :
    bitVal a + bitVal b = 1 → a ≠ b := by
  cases a <;> cases b <;> decide

theorem triangle_bit (p a b c : Bool) :
    bitVal a + bitVal b + bitVal c = bitVal p →
      c = BinaryCarry.xor (BinaryCarry.xor a b) p := by
  cases p <;> cases a <;> cases b <;> cases c <;> decide

inductive Profile {ι : Type*} (u : ι → Nat) (bit : ι → Bool)
    (S : Nat → Bool → Prop) (a : Nat) : Prop
  | empty (notAllowed : ∀ b, ¬ S a b) (unused : ∀ i, u i ≠ a)
  | single (i : ι) (atSlot : u i = a)
      (only : ∀ j, u j = a → j = i) (mask : ∀ b, S a b ↔ b = bit i)
  | double (i j : ι) (first : u i = a) (second : u j = a)
      (only : ∀ k, u k = a → k = i ∨ k = j)
      (parity : bitVal (bit i) + bitVal (bit j) = 1) (mask : ∀ b, S a b)

theorem profile_properties {ι : Type*} {h : Nat} {u : ι → Nat}
    {bit : ι → Bool} {S : Nat → Bool → Prop}
    (hu : ∀ i, u i < h) (p : ∀ a, a < h → Profile u bit S a) :
    (∀ i, S (u i) (bit i)) ∧
    (∀ a b, a < h → S a b → ∃ i, u i = a ∧ bit i = b) ∧
    (∀ i j, u i = u j → bit i = bit j → i = j) := by
  constructor
  · intro i
    cases p (u i) (hu i) with
    | empty _ unused => exact (unused i rfl).elim
    | single j _ only mask =>
      have e : i = j := only i rfl
      exact (mask (bit i)).mpr (congrArg bit e)
    | double _ _ _ _ _ _ mask => exact mask _
  · constructor
    · intro a b ha hs
      cases p a ha with
      | empty notAllowed _ => exact (notAllowed b hs).elim
      | single i hi _ mask => exact ⟨i,hi,((mask b).mp hs).symm⟩
      | double i j hi hj _ parity _ =>
        have hd := bit_parity_distinct _ _ parity
        by_cases hbi : bit i = b
        · exact ⟨i,hi,hbi⟩
        · have hbj : bit j = b := by
            cases h₁ : bit i <;> cases h₂ : bit j <;> cases b <;> simp_all
          exact ⟨j,hj,hbj⟩
    · intro i j he hb
      cases p (u i) (hu i) with
      | empty _ unused => exact (unused i rfl).elim
      | single k _ only _ => exact (only i rfl).trans (only j he.symm).symm
      | double a b _ _ only parity _ =>
        have hd := bit_parity_distinct _ _ parity
        rcases only i rfl with hi | hi <;> rcases only j he.symm with hj | hj
        · exact hi.trans hj.symm
        · exact (hd (by simpa only [hi,hj] using hb)).elim
        · exact (hd (by simpa only [hi,hj] using hb.symm)).elim
        · exact hi.trans hj.symm

/-- A triangle/resource incidence assignment with the prescribed carries and
double-colour parities gives a genuine rainbow perfect lift. -/
theorem lift_with_triangle_equations {ι : Type*} {h : Nat}
    {u v : ι → Nat} {ub vb zb : ι → Bool} {R C : Nat → Bool → Prop}
    (hu : ∀ i, u i < h) (hv : ∀ i, v i < h)
    (ru : ∀ a, a<h → Profile u ub R a)
    (cv : ∀ a, a<h → Profile v vb C a)
    (ht : ∀ i, bitVal (ub i) + bitVal (vb i) + bitVal (zb i) =
        bitVal (BinaryCarry.carry h (u i) (v i)))
    (hc : ∀ i j, i ≠ j → BinaryCarry.base h (u i) (v i) =
        BinaryCarry.base h (u j) (v j) → bitVal (zb i) + bitVal (zb j) = 1) :
    ∃ r c : ι → Nat, Function.Injective r ∧ Function.Injective c ∧
      (∀ z, LiftInterface.used h R z ↔ ∃ i, r i = z) ∧
      (∀ z, LiftInterface.used h C z ↔ ∃ i, c i = z) ∧
      Function.Injective (fun i => (r i+c i)%(2*h)) := by
  obtain ⟨ur,uo,ui⟩ := profile_properties hu ru
  obtain ⟨cr,co,ci⟩ := profile_properties hv cv
  apply LiftInterface.lift_rainbow hu hv ur cr uo co ui ci
  intro i j hb he
  have hi := triangle_bit _ _ _ _ (ht i)
  have hj := triangle_bit _ _ _ _ (ht j)
  change BinaryCarry.xor (BinaryCarry.xor (ub i) (vb i)) (BinaryCarry.carry h (u i) (v i)) =
    BinaryCarry.xor (BinaryCarry.xor (ub j) (vb j)) (BinaryCarry.carry h (u j) (v j)) at he
  have he' : zb i = zb j := hi.trans (he.trans hj.symm)
  by_cases hij : i = j
  · exact hij
  · exact (bit_parity_distinct _ _ (hc i j hij hb) he').elim

#print axioms profile_properties
#print axioms lift_with_triangle_equations

end DensePrime.LiftRealization
