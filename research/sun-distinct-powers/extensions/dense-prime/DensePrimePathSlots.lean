import DensePrimeBinaryCarry
import Mathlib.Logic.Equiv.Basic

/-! The two families of edges of a lifted path: an identity edge at every
base index except the cut, and a directed path edge at every valid step.
We verify row and column slots simultaneously by their offset. -/

namespace DensePrime.PathSlots

open DensePrime.BinaryCarry

abbrev Diag (h c : Nat) := {j : Nat // j < h ∧ j ≠ c}
abbrev Step (h : Nat) := {j : Nat // j + 1 < h}
abbrev Edge (h c : Nat) := Diag h c ⊕ Step h

def offset (col : Bool) : Nat := if col then 1 else 0
def endHole (h : Nat) (col : Bool) : Nat := if col then 0 else h-1

def index {h c : Nat} (col : Bool) : Edge h c → Nat
  | .inl j => j.val
  | .inr j => j.val + offset col

def bit {h c : Nat} (col cutBit : Bool) (phase : Nat → Bool) :
    Edge h c → Bool
  | .inl j => !phase j.val
  | .inr j =>
    if j.val + offset col = c then cutBit else phase (j.val + offset col)

def mask (h c : Nat) (col cutBit : Bool) (phase : Nat → Bool) (i : Nat) (b : Bool) :
    Prop := (i = c → b = cutBit) ∧ (i = endHole h col → b = !phase i)

theorem index_lt {h c : Nat} (col : Bool) (e : Edge h c) : index col e < h := by
  cases e with
  | inl j => exact j.property.1
  | inr j =>
    have hj := j.property
    cases col <;> simp [index,offset] <;> omega

private theorem cut_ne_end {h c : Nat} (hc : 0 < c) (ht : c < h - 1) (col : Bool) :
    c ≠ endHole h col := by
  cases col <;> simp [endHole] <;> omega

private theorem step_ne_end {h : Nat} (col : Bool) (j : Step h) :
    j.val + offset col ≠ endHole h col := by
  have hj := j.property
  cases col <;> simp [offset,endHole] <;> omega

private theorem exists_step {h i : Nat} (col : Bool) (hi : i < h)
    (hn : i ≠ endHole h col) : ∃ j : Step h, j.val + offset col = i := by
  cases col
  · have hj : i + 1 < h := by simp [endHole] at hn; omega
    exact ⟨⟨i,hj⟩, by simp [offset]⟩
  · have hi₀ : i ≠ 0 := by simpa [endHole] using hn
    refine ⟨⟨i-1, by omega⟩, ?_⟩
    simp [offset]
    omega

theorem holds_mask {h c : Nat} (col cutBit : Bool) (phase : Nat → Bool)
    (e : Edge h c) : mask h c col cutBit phase (index col e) (bit col cutBit phase e) := by
  cases e with
  | inl j =>
    constructor
    · exact fun hj => (j.property.2 hj).elim
    · intro _
      rfl
  | inr j =>
    constructor
    · intro hj
      change j.val + offset col = c at hj
      simp [bit, hj]
    · exact fun hj => (step_ne_end col j hj).elim

theorem slots_onto {h c i : Nat} (hc : 0 < c) (ht : c < h - 1)
    (col cutBit : Bool) (phase : Nat → Bool) (b : Bool) (hi : i < h)
    (hm : mask h c col cutBit phase i b) :
    ∃ e : Edge h c, index col e = i ∧ bit col cutBit phase e = b := by
  by_cases hic : i = c
  · subst i
    obtain ⟨j,hj⟩ := exists_step col hi (cut_ne_end hc ht col)
    exact ⟨.inr j, hj, by simp [bit,hj,(hm.1 rfl).symm]⟩
  · by_cases he : i = endHole h col
    · exact ⟨.inl ⟨i, hi, hic⟩, rfl, (hm.2 he).symm⟩
    · by_cases hb : b = !phase i
      · exact ⟨.inl ⟨i,hi,hic⟩,rfl,hb.symm⟩
      · have hbp : b = phase i := by
          cases h : phase i <;> cases b <;> simp_all
        obtain ⟨j,hj⟩ := exists_step col hi he
        exact ⟨.inr j,hj,by simp [bit,hj,hic,hbp]⟩

theorem slots_injective {h c : Nat} (col cutBit : Bool) (phase : Nat → Bool)
    (e f : Edge h c) (he : index col e = index col f)
    (hb : bit col cutBit phase e = bit col cutBit phase f) : e = f := by
  cases e with
  | inl j =>
    cases f with
    | inl k => exact congrArg Sum.inl (Subtype.ext he)
    | inr k =>
      change j.val = k.val + offset col at he
      have hj := j.property.2
      change (!phase j.val) = (if k.val + offset col = c then cutBit else
        phase (k.val + offset col)) at hb
      rw [← he, if_neg hj] at hb
      cases h : phase j.val <;> simp [h] at hb
  | inr j =>
    cases f with
    | inl k =>
      change j.val+offset col = k.val at he
      have hk := k.property.2
      change (if j.val + offset col = c then cutBit else phase (j.val + offset col)) =
        (!phase k.val) at hb
      rw [he, if_neg hk] at hb
      cases h : phase k.val <;> simp [h] at hb
    | inr k =>
      change j.val + offset col = k.val + offset col at he
      exact congrArg Sum.inr (Subtype.ext (Nat.add_right_cancel he))

/-- A matching on a board of cyclic representatives with two holes on each side. -/
abbrev Live (h a b : Nat) := {x : Nat // x < 2*h ∧ x ≠ a ∧ x ≠ b}
def Rainbow (h a b d e : Nat) : Prop :=
  ∃ f : Live h a b → Live h d e, Function.Bijective f ∧
    Function.Injective (fun x => (x.val+(f x).val) % (2*h))

/-- Convert independent, covering row and column enumerations to an actual
bijection of the two surviving sides. -/
theorem rainbow_of_index {I : Type*} {h a b d e : Nat}
    (r c : I → Nat) (hr : Function.Injective r) (hc : Function.Injective c)
    (rr : ∀ x, (x < 2*h ∧ x ≠ a ∧ x ≠ b) ↔ ∃ i, r i = x)
    (cr : ∀ x, (x < 2*h ∧ x ≠ d ∧ x ≠ e) ↔ ∃ i, c i = x)
    (hcolor : Function.Injective (fun i => (r i+c i)%(2*h))) :
    Rainbow h a b d e := by
  let R : I → Live h a b := fun i => ⟨r i,(rr _).mpr ⟨i,rfl⟩⟩
  let C : I → Live h d e := fun i => ⟨c i,(cr _).mpr ⟨i,rfl⟩⟩
  have hR : Function.Bijective R := by
    constructor
    · intro i j he
      exact hr (congrArg (fun x : Live h a b => x.val) he)
    · intro x
      obtain ⟨i,hi⟩ := (rr x.val).mp x.property
      exact ⟨i,Subtype.ext hi⟩
  have hC : Function.Bijective C := by
    constructor
    · intro i j he
      exact hc (congrArg (fun x : Live h d e => x.val) he)
    · intro x
      obtain ⟨i,hi⟩ := (cr x.val).mp x.property
      exact ⟨i,Subtype.ext hi⟩
  let RE := Equiv.ofBijective R hR
  let CE := Equiv.ofBijective C hC
  let f := RE.symm.trans CE
  refine ⟨f,f.bijective,?_⟩
  intro x y hxy
  have hvalue (x : Live h a b) : (x.val+(f x).val)%(2*h) =
      (r (RE.symm x)+c (RE.symm x))%(2*h) := by
    have hrow : r (RE.symm x) = x.val :=
      congrArg (fun z : Live h a b => z.val) (RE.apply_symm_apply x)
    rw [hrow]
    rfl
  change (x.val+(f x).val)%(2*h) = (y.val+(f y).val)%(2*h) at hxy
  rw [hvalue,hvalue] at hxy
  exact RE.symm.injective (hcolor hxy)

#print axioms holds_mask
#print axioms slots_onto
#print axioms slots_injective
#print axioms rainbow_of_index

end DensePrime.PathSlots
