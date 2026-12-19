import DensePrimeBinaryCarry

/-! The abstract two-layer lifting interface. A projected incidence
construction specifies which base/high-bit slots are used. Separation of
those slots and the binary carry identity then certify a rainbow matching. -/

namespace DensePrime.LiftInterface

open DensePrime.BinaryCarry

def used (h : Nat) (S : Nat → Bool → Prop) (z : Nat) : Prop :=
  ∃ a b, a < h ∧ S a b ∧ encode h a b = z

section

universe w

variable {ι : Type w} {h : Nat} {u v : ι → Nat} {ub vb : ι → Bool}

/-- A base/high-bit assignment covers exactly the requested lifted slots. -/
theorem range_of_slots {S : Nat → Bool → Prop} (hu : ∀ i, u i < h)
    (allowed : ∀ i, S (u i) (ub i))
    (onto : ∀ a b, a < h → S a b → ∃ i, u i = a ∧ ub i = b) (z : Nat) :
    used h S z ↔ ∃ i, encode h (u i) (ub i) = z := by
  constructor
  · intro hz
    obtain ⟨a,b,ha,hs,he⟩ := hz
    obtain ⟨i,hua,hub⟩ := onto a b ha hs
    exact ⟨i, by simpa only [hua,hub] using he⟩
  · intro hz
    obtain ⟨i,hi⟩ := hz
    exact ⟨u i, ub i, hu i, allowed i, hi⟩

/-- Distinct projected base/bit slots guarantee injectivity after lifting. -/
theorem injective_of_slots (hu : ∀ i, u i < h)
    (unique : ∀ i j, u i = u j → ub i = ub j → i = j) :
    Function.Injective (fun i => encode h (u i) (ub i)) := by
  intro i j eq
  have ⟨hbase,hbit⟩ := encode_inj (hu i) (hu j) eq
  exact unique i j hbase hbit

/-- The lift of a projected set of matching edges is perfect on its
prescribed slots, and rainbow once the output slots are distinct. -/
theorem lift_rainbow
    {R C : Nat → Bool → Prop}
    (hu : ∀ i, u i < h) (hv : ∀ i, v i < h)
    (ru : ∀ i, R (u i) (ub i)) (rv : ∀ i, C (v i) (vb i))
    (ou : ∀ a b, a < h → R a b → ∃ i, u i = a ∧ ub i = b)
    (ov : ∀ a b, a < h → C a b → ∃ i, v i = a ∧ vb i = b)
    (iu : ∀ i j, u i = u j → ub i = ub j → i = j)
    (iv : ∀ i j, v i = v j → vb i = vb j → i = j)
    (ic : ∀ i j,
      base h (u i) (v i) = base h (u j) (v j) →
      high h (u i) (v i) (ub i) (vb i) = high h (u j) (v j) (ub j) (vb j) → i = j) :
    ∃ r c : ι → Nat, Function.Injective r ∧ Function.Injective c ∧
      (∀ z, used h R z ↔ ∃ i, r i = z) ∧
      (∀ z, used h C z ↔ ∃ i, c i = z) ∧
      Function.Injective (fun i => (r i + c i) % (2*h)) := by
  let r : ι → Nat := fun i => encode h (u i) (ub i)
  let c : ι → Nat := fun i => encode h (v i) (vb i)
  refine ⟨r,c,injective_of_slots hu iu,injective_of_slots hv iv,
    range_of_slots hu ru ou, range_of_slots hv rv ov,?_⟩
  intro i j eq
  change (encode h (u i) (ub i) + encode h (v i) (vb i)) % (2*h) =
    (encode h (u j) (ub j) + encode h (v j) (vb j)) % (2*h) at eq
  rw [encode_add_mod (hu i) (hv i), encode_add_mod (hu j) (hv j)] at eq
  have ⟨hb,he⟩ := encode_inj (base_lt (hu i) (hv i)) (base_lt (hu j) (hv j)) eq
  exact ic i j hb he

end

#print axioms lift_rainbow

end DensePrime.LiftInterface
