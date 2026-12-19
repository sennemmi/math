import DensePrimeBinaryCarry
import Mathlib.Tactic.SplitIfs

/-! A direct two-hole construction for the normalized antipodal pairs on
both sides of an even cyclic table. The two parity cases use different
high-bit assignments; neither needs an incidence-tree search. -/

namespace DensePrime.BothAntipodal

open DensePrime.BinaryCarry

abbrev Base (h : Nat) := {u : Nat // 0 < u ∧ u < h}
abbrev Index (h : Nat) := Base h × Bool

def Allowed (h a : Nat) : Prop := a < 2 * h ∧ a ≠ 0 ∧ a ≠ h

private def next {h : Nat} (hh : 3 ≤ h) (u : Base h) : Base h :=
  if hu : u.val + 1 < h then ⟨u.val + 1, by omega, hu⟩ else ⟨1, by omega, by omega⟩

private def prev {h : Nat} (hh : 3 ≤ h) (u : Base h) : Base h :=
  if hu : 1 < u.val then
    ⟨u.val - 1, by omega, by have := u.property.2; omega⟩
  else ⟨h - 1, by omega, by omega⟩

private theorem prev_next {h : Nat} (hh : 3 ≤ h) (u : Base h) :
    prev hh (next hh u) = u := by
  have hu0 := u.property.1
  have htop := u.property.2
  apply Subtype.ext
  by_cases hc : u.val + 1 < h
  · have ht : 1 < u.val + 1 := by omega
    simp [next, prev, hc, ht]
  · simp [next, prev, hc] <;> omega

private theorem next_prev {h : Nat} (hh : 3 ≤ h) (u : Base h) :
    next hh (prev hh u) = u := by
  have hu0 := u.property.1
  have htop := u.property.2
  apply Subtype.ext
  by_cases hc : 1 < u.val
  · have ht : u.val - 1 + 1 < h := by omega
    simp [next, prev, hc, ht] <;> omega
  · have ht : ¬(h - 1 + 1 < h) := by omega
    simp [next, prev, hc, ht] <;> omega

private def shift {h : Nat} (hh : 3 ≤ h) (v : Index h) : Index h :=
  (if v.2 then next hh v.1 else v.1, v.2)

private theorem shift_injective {h : Nat} (hh : 3 ≤ h) :
    Function.Injective (shift hh) := by
  rintro ⟨u,e⟩ ⟨v,f⟩ eq
  have hf : e = f := congrArg Prod.snd eq
  subst f
  cases e
  · exact Prod.ext (congrArg Prod.fst eq) rfl
  · have q : next hh u = next hh v := congrArg Prod.fst eq
    exact Prod.ext (by simpa only [prev_next] using congrArg (prev hh) q) rfl

private theorem shift_surjective {h : Nat} (hh : 3 ≤ h) :
    Function.Surjective (shift hh) := by
  rintro ⟨u,e⟩
  cases e
  · exact ⟨(u,false), rfl⟩
  · exact ⟨(prev hh u,true), by simp [shift, next_prev]⟩

private theorem xor_twice (a b : Bool) : BinaryCarry.xor a (BinaryCarry.xor a b) = b := by
  cases a <;> cases b <;> rfl

private def place {h : Nat} (low : Nat → Bool) (p : Index h) : Nat :=
  encode h p.1.val (BinaryCarry.xor (low p.1.val) p.2)

private theorem place_inj {h : Nat} (low : Nat → Bool) :
    Function.Injective (place (h := h) low) := by
  rintro ⟨u,e⟩ ⟨v,f⟩ eq
  have ⟨hu,hb⟩ := encode_inj u.property.2 v.property.2 eq
  have hz : u = v := Subtype.ext hu
  subst v
  have he : e = f := by
    simpa only [xor_twice] using congrArg (BinaryCarry.xor (low u.val)) hb
  exact Prod.ext rfl he

private theorem allowed_encode {h : Nat} (u : Base h) (e : Bool) :
    Allowed h (encode h u.val e) := by
  have hp := u.property.1
  have hb := u.property.2
  refine ⟨encode_lt hb e, ?_, ?_⟩
  all_goals cases e <;> simp [encode] <;> omega

private theorem place_range {h : Nat} (low : Nat → Bool) (a : Nat) :
    Allowed h a ↔ ∃ p : Index h, place low p = a := by
  constructor
  · intro ha
    obtain ⟨u,e,hu,he⟩ := encode_surj ha.1
    have hp : 0 < u := by
      by_cases hz : u = 0
      · subst u
        cases e
        · exact (ha.2.1 (by simpa [encode] using he.symm)).elim
        · exact (ha.2.2 (by simpa [encode] using he.symm)).elim
      · omega
    refine ⟨(⟨u,hp,hu⟩, BinaryCarry.xor (low u) e), ?_⟩
    simpa only [place, xor_twice] using he
  · rintro ⟨p,rfl⟩
    exact allowed_encode p.1 (BinaryCarry.xor (low p.1.val) p.2)

private def rowLow (h u : Nat) : Bool := if h % 2 = 0 then decide (h / 2 < u) else false

private def colLow (h u : Nat) : Bool :=
  if h % 2 = 0 then decide (h / 2 < u) else decide (u = h / 2 + 1)

def row {h : Nat} (p : Index h) : Nat := place (rowLow h) p

def col {h : Nat} (hh : 3 ≤ h) (p : Index h) : Nat :=
  place (colLow h) (shift hh p)

private def expected {h : Nat} (p : Index h) : Nat :=
  if p.2 then
    if p.1.val + 1 < h then
      if p.1.val = h / 2 then (if h % 2 = 0 then 1 else 0) else 2 * p.1.val + 1
    else if h % 2 = 0 then 0 else h
  else if h % 2 ≠ 0 ∧ p.1.val = h / 2 + 1 then 1 else 2 * p.1.val

private theorem expected_lt {h : Nat} (hh : 3 ≤ h) (p : Index h) :
    expected p < 2 * h := by
  obtain ⟨u,e⟩ := p
  have hu := u.property.2
  cases e <;> simp [expected] <;> (try split_ifs) <;> omega

private theorem sum_shape {h : Nat} (hh : 3 ≤ h) (p : Index h) :
    row p + col hh p = expected p ∨ row p + col hh p = expected p + 2 * h := by
  obtain ⟨u,e⟩ := p
  have hp := u.property.1
  have hb := u.property.2
  by_cases he : h % 2 = 0 <;>
    cases e <;>
    by_cases hn : u.val + 1 < h <;>
    simp [row, col, shift, next, place, rowLow, colLow, expected, encode, BinaryCarry.xor, he, hn] <;>
    (try split_ifs) <;> omega

private theorem colour_expected {h : Nat} (hh : 3 ≤ h) (p : Index h) :
    (row p + col hh p) % (2*h) = expected p := by
  have hb := expected_lt hh p
  rcases sum_shape hh p with ha | ha
  · rw [ha, Nat.mod_eq_of_lt hb]
  · rw [ha, Nat.add_mod, Nat.mod_self, Nat.add_zero, Nat.mod_mod, Nat.mod_eq_of_lt hb]

private theorem expected_inj {h : Nat} (hh : 3 ≤ h) :
    Function.Injective (expected (h := h)) := by
  rintro ⟨u,e⟩ ⟨v,f⟩ heq
  have hu0 := u.property.1
  have hu1 := u.property.2
  have hv0 := v.property.1
  have hv1 := v.property.2
  have H : u.val = v.val ∧ e = f := by
    by_cases he : h % 2 = 0 <;>
      cases e <;> cases f <;>
      simp [expected, he] at heq ⊢ <;> (try split_ifs at heq) <;> omega
  exact Prod.ext (Subtype.ext H.1) H.2

/-- Perfect rainbow matching after deleting exactly `0` and `h`
from both sides of the additive \(2h\)-cycle. -/
theorem both_antipodal_rainbow {h : Nat} (hh : 3 ≤ h) :
    Function.Injective (row (h := h)) ∧ Function.Injective (col hh) ∧
      (∀ a, Allowed h a ↔ ∃ p : Index h, row p = a) ∧
      (∀ a, Allowed h a ↔ ∃ p, col hh p = a) ∧
      Function.Injective (fun p => (row p + col hh p) % (2*h)) := by
  refine ⟨place_inj _, (place_inj _).comp (shift_injective hh),
    place_range _, ?_, ?_⟩
  · intro a
    rw [place_range (colLow h) a]
    constructor
    · rintro ⟨p,hp⟩
      obtain ⟨q,hq⟩ := shift_surjective hh p
      exact ⟨q, by simpa only [col, hq] using hp⟩
    · rintro ⟨p,hp⟩
      exact ⟨shift hh p, hp⟩
  · intro p q hEq
    apply expected_inj hh
    simpa only [colour_expected] using hEq

#print axioms both_antipodal_rainbow

end DensePrime.BothAntipodal
