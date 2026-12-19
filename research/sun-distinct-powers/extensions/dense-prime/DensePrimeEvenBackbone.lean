import DensePrimeTwoHoleTransport
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.SplitIfs

/-! Uniform normalized one-hole scaffold, valid for both parities
of the half-order. In particular it applies to every even h=2s. -/
namespace DensePrime.EvenBackbone

open DensePrime.PathSlots DensePrime.TwoHoleTransport

def backbone (h r : Nat) : Nat := if r≤h then r+h-1 else r-(h)
def unback (h c : Nat) : Nat := if c≥h then c+1-h else c+(h)

theorem backbone_bounds {h r : Nat} (hr₀ : 0<r) (hr : r<2*h) :
    0<backbone h r ∧ backbone h r<2*h := by
  unfold backbone
  split <;> omega

theorem unback_bounds {h c : Nat} (hc₀ : 0<c) (hc : c<2*h) :
    0<unback h c ∧ unback h c<2*h := by
  unfold unback
  split <;> omega

theorem unback_backbone {h r : Nat} (hr₀ : 0<r) (hr : r<2*h) :
    unback h (backbone h r)=r := by
  unfold backbone unback
  split_ifs <;> omega

theorem backbone_unback {h c : Nat} (hc₀ : 0<c) (hc : c<2*h) :
    backbone h (unback h c)=c := by
  unfold backbone unback
  split_ifs <;> omega

theorem bb_inj {h r t : Nat} (hr₀ : 0<r) (hr : r<2*h)
    (ht₀ : 0<t) (ht : t<2*h) (he : backbone h r=backbone h t) : r=t := by
  have H := congrArg (unback h) he
  rwa [unback_backbone hr₀ hr,unback_backbone ht₀ ht] at H

private theorem mod_two {n x : Nat} (h : x<2*n) : x%n=if x<n then x else x-n := by
  by_cases H : x<n
  · rw [if_pos H,Nat.mod_eq_of_lt H]
  · rw [if_neg H]
    have e : x=(x-n)+n := by omega
    calc
      x%n=((x-n)+n)%n := congrArg (fun i => i%n) e
      _=x-n := by rw [Nat.add_mod,Nat.mod_self,Nat.add_zero,Nat.mod_mod,Nat.mod_eq_of_lt (by omega)]

private theorem size_color {h r : Nat} (hr : r<2*h) : r+backbone h r<2*(2*h) := by
  unfold backbone
  split <;> omega

theorem backbone_colour_injective {h r t : Nat} (hr₀ : 0<r) (hr : r<2*h)
    (ht₀ : 0<t) (ht : t<2*h)
    (he : (r+backbone h r)%(2*h)=(t+backbone h t)%(2*h)) : r=t := by
  rw [mod_two (size_color hr),mod_two (size_color ht)] at he
  unfold backbone at he
  split_ifs at he <;> omega

theorem backbone_colour_ne_h {h r : Nat} (hr₀ : 0<r) (hr : r<2*h) :
    (r+backbone h r)%(2*h)≠h := by
  rw [mod_two (size_color hr)]
  unfold backbone
  split_ifs <;> omega

/-- If both holes remove one edge of the normalized scaffold, the remaining
edges already solve the two-hole instance. -/
theorem remove_scaffold_edge {h R : Nat} (h₀ : 0<R) (hR : R<2*h) :
    Rainbow (h) 0 R 0 (backbone h R) := by
  let I := {i : Nat // i<2*h ∧ i≠0 ∧ i≠R}
  let col : I → Nat := fun i => backbone h i.val
  refine rainbow_of_index Subtype.val col Subtype.val_injective ?_ ?_ ?_ ?_
  · intro i j he
    exact Subtype.ext (bb_inj (by have := i.property.2.1; omega) i.property.1
      (by have := j.property.2.1; omega) j.property.1 he)
  · intro x
    constructor
    · intro hx
      exact ⟨⟨x,hx⟩,rfl⟩
    · rintro ⟨i,rfl⟩
      exact i.property
  · intro x
    constructor
    · rintro ⟨hx,hx₀,hxR⟩
      have hx' : x<2*h := by omega
      obtain ⟨hi₀,hi⟩ := unback_bounds (by omega : 0<x) hx'
      have HH := backbone_unback (by omega : 0<x) hx'
      refine ⟨⟨unback h x,hi,by omega,?_⟩,HH⟩
      intro eq
      apply hxR
      exact HH.symm.trans (congrArg (backbone h) eq)
    · rintro ⟨i,rfl⟩
      obtain ⟨H₀,H₁⟩ := backbone_bounds (h:=h) (r:=i.val)
        (by have := i.property.2.1; omega) i.property.1
      change backbone h i.val < 2*h ∧ backbone h i.val ≠ 0 ∧
        backbone h i.val ≠ backbone h R
      exact ⟨H₁, Nat.ne_of_gt H₀, fun he => i.property.2.2
        (bb_inj (by have := i.property.2.1; omega) i.property.1 h₀ hR he)⟩
  · intro i j he
    apply Subtype.ext
    change (i.val+backbone h i.val)%(2*(h))=(j.val+backbone h j.val)%(2*(h)) at he
    exact backbone_colour_injective (by have := i.property.2.1; omega) i.property.1
      (by have := j.property.2.1; omega) j.property.1 he

/-- The row relabeling underlying the two-row exchange: the deleted
row is also relabeled, so the column that it loses is the desired hole. -/
def turn (s r : Nat) : Nat :=
  if r=s+1 then 3*s+1 else if r=3*s+1 then 3*s else if r=3*s then s+1 else r

def unturn (s r : Nat) : Nat :=
  if r=3*s+1 then s+1 else if r=3*s then 3*s+1 else if r=s+1 then 3*s else r

private theorem turn_bounds {s r : Nat} (hs : 2≤s) (hr₀ : 0<r) (hr : r<4*s) :
    0<turn s r ∧ turn s r<4*s := by
  unfold turn
  split_ifs <;> omega

private theorem unturn_bounds {s r : Nat} (hs : 2≤s) (hr₀ : 0<r) (hr : r<4*s) :
    0<unturn s r ∧ unturn s r<4*s := by
  unfold unturn
  split_ifs <;> omega

private theorem unturn_turn {s r : Nat} (hs : 2≤s) : unturn s (turn s r)=r := by
  unfold unturn turn
  split_ifs <;> omega

private theorem turn_unturn {s r : Nat} (hs : 2≤s) : turn s (unturn s r)=r := by
  unfold unturn turn
  split_ifs <;> omega

def switched (s r : Nat) : Nat := backbone (2*s) (turn s r)

private theorem switched_inj {s r t : Nat} (hs : 2≤s) (hr₀ : 0<r) (hr : r<4*s)
    (ht₀ : 0<t) (ht : t<4*s) (he : switched s r=switched s t) : r=t := by
  obtain ⟨h₁,h₂⟩ := turn_bounds hs hr₀ hr
  obtain ⟨h₃,h₄⟩ := turn_bounds hs ht₀ ht
  have eq := congrArg (unturn s) (bb_inj (h:=2*s) h₁ (by omega) h₃ (by omega) he)
  rwa [unturn_turn hs,unturn_turn hs] at eq

private theorem switched_at_hole {s : Nat} (hs : 2≤s) : switched s (s+1)=s+1 := by
  unfold switched turn backbone
  split_ifs <;> omega

private theorem raw_colour_expand {s r : Nat} (hs : 2≤s) (hr : r<4*s) :
    r+switched s r<2*(4*s) := by
  unfold switched backbone turn
  split_ifs <;> omega

private theorem colour_rule {s r : Nat} (hs : 2≤s) (hr : r<4*s) (H : r≠s+1) :
    (r+switched s r)%(4*s)=
      if r=3*s then 2*s else if r=3*s+1 then 1 else
        (r+backbone (2*s) r)%(4*s) := by
  have hb := size_color (h:=2*s) (r:=r) (by omega)
  have hb' : r + backbone (2*s) r < 2*(4*s) := by omega
  rw [mod_two (raw_colour_expand hs hr),mod_two hb']
  unfold switched backbone turn
  split_ifs <;> omega

private theorem hole_colour {s : Nat} (hs : 2≤s) :
    (s+1+backbone (2*s) (s+1))%(4*s)=1 := by
  have hb := size_color (h:=2*s) (r:=s+1) (by omega)
  have hb' : s+1+backbone (2*s) (s+1) < 2*(4*s) := by omega
  rw [mod_two hb']
  unfold backbone
  split_ifs <;> omega

private theorem switched_colour_inj {s r t : Nat} (hs : 2≤s)
    (hr₀ : 0<r) (hr : r<4*s) (hrh : r≠s+1)
    (ht₀ : 0<t) (ht : t<4*s) (hth : t≠s+1)
    (he : (r+switched s r)%(4*s)=(t+switched s t)%(4*s)) : r=t := by
  let C := fun x => (x+backbone (2*s) x)%(4*s)
  have Hs : C (s+1)=1 := hole_colour hs
  have A (x : Nat) (hx₀ : 0<x) (hx : x<4*s) (hh : x≠s+1) :
      C x≠1 ∧ C x≠2*s := by
    refine ⟨?_,?_⟩
    · intro e
      apply hh
      apply backbone_colour_injective (h:=2*s) hx₀ (by omega) (by omega) (by omega)
      simpa only [show 2*(2*s)=4*s by omega] using e.trans Hs.symm
    · simpa only [show 2*(2*s)=4*s by omega] using
        backbone_colour_ne_h (h:=2*s) hx₀ (by omega)
  rw [colour_rule hs hr hrh,colour_rule hs ht hth] at he
  change (if r=3*s then 2*s else if r=3*s+1 then 1 else C r) =
    (if t=3*s then 2*s else if t=3*s+1 then 1 else C t) at he
  split_ifs at he
  all_goals first
    | omega
    | apply backbone_colour_injective (h:=2*s) hr₀ (by omega) ht₀ (by omega)
      simpa only [show 2*(2*s)=4*s by omega] using he
    | exact False.elim ((A r hr₀ hr hrh).1 he)
    | exact False.elim ((A r hr₀ hr hrh).2 he)
    | exact False.elim ((A t ht₀ ht hth).1 he.symm)
    | exact False.elim ((A t ht₀ ht hth).2 he.symm)

/-- The normalized two-swap board itself works for every s≥2.
Even s is needed only to make the normalized gap s+1 a unit mod 4s. -/
theorem two_swap_rainbow {s : Nat} (hs : 2≤s) :
    Rainbow (2*s) 0 (s+1) 0 (s+1) := by
  let I := {i : Nat // i<4*s ∧ i≠0 ∧ i≠s+1}
  let col : I → Nat := fun i => switched s i.val
  refine rainbow_of_index Subtype.val col Subtype.val_injective ?_ ?_ ?_ ?_
  · intro i j he
    exact Subtype.ext (switched_inj hs (by have := i.property.2.1; omega) i.property.1
      (by have := j.property.2.1; omega) j.property.1 he)
  · intro x
    constructor
    · intro hx
      exact ⟨⟨x,by simpa only [show 2*(2*s)=4*s by omega] using hx⟩,rfl⟩
    · rintro ⟨i,rfl⟩
      simpa only [show 2*(2*s)=4*s by omega] using i.property
  · intro x
    constructor
    · rintro ⟨hx,hx₀,hxR⟩
      have hx' : x<4*s := by omega
      obtain ⟨hi₀,hi⟩ := unback_bounds (h:=2*s) (by omega : 0<x) (by omega : x<2*(2*s))
      obtain ⟨hj₀,hj⟩ := unturn_bounds hs hi₀ (by omega)
      have HH : switched s (unturn s (unback (2*s) x))=x := by
        rw [switched,turn_unturn hs,backbone_unback (h:=2*s) (by omega : 0<x) (by omega : x<2*(2*s))]
      refine ⟨⟨unturn s (unback (2*s) x),hj,by omega,?_⟩,HH⟩
      intro eq
      apply hxR
      exact HH.symm.trans ((congrArg (switched s) eq).trans (switched_at_hole hs))
    · rintro ⟨i,rfl⟩
      obtain ⟨hi₀,hi⟩ := turn_bounds hs (by have := i.property.2.1; omega) i.property.1
      obtain ⟨H₀,H₁⟩ := backbone_bounds (h:=2*s) hi₀ (by omega : turn s i.val<2*(2*s))
      change switched s i.val<2*(2*s) ∧ switched s i.val≠0 ∧ switched s i.val≠s+1
      refine ⟨by unfold switched; omega,by unfold switched; omega,?_⟩
      intro he
      exact i.property.2.2 (switched_inj hs (by have := i.property.2.1; omega) i.property.1
        (by omega) (by omega) (he.trans (switched_at_hole hs).symm))
  · intro i j he
    apply Subtype.ext
    change (i.val+switched s i.val)%(2*(2*s))=(j.val+switched s j.val)%(2*(2*s)) at he
    rw [show 2*(2*s)=4*s by omega] at he
    exact switched_colour_inj hs (by have := i.property.2.1; omega) i.property.1 i.property.2.2
      (by have := j.property.2.1; omega) j.property.1 j.property.2.2 he

#print axioms backbone_bounds
#print axioms unback_backbone
#print axioms backbone_unback
#print axioms backbone_colour_injective
#print axioms backbone_colour_ne_h
#print axioms remove_scaffold_edge
#print axioms two_swap_rainbow

end DensePrime.EvenBackbone
