import DensePrimeTwoHoleTransport
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.SplitIfs

/-! Direct normalized odd one-hole backbone and the three-row switch
for equal projected unit gaps. Here h=2*m+1, s=m+1, q=4*m+2. -/
namespace DensePrime.OddSameDirect

open DensePrime.PathSlots DensePrime.TwoHoleTransport

def backbone (m r : Nat) : Nat := if r≤2*m+1 then r+2*m else r-(2*m+1)
def unback (m c : Nat) : Nat := if c≥2*m+1 then c-2*m else c+(2*m+1)

theorem backbone_bounds {m r : Nat} (hr₀ : 0<r) (hr : r<4*m+2) :
    0<backbone m r ∧ backbone m r<4*m+2 := by
  unfold backbone
  split <;> omega

private theorem unback_bounds {m c : Nat} (hc₀ : 0<c) (hc : c<4*m+2) :
    0<unback m c ∧ unback m c<4*m+2 := by
  unfold unback
  split <;> omega

private theorem unback_backbone {m r : Nat} (hr₀ : 0<r) (hr : r<4*m+2) :
    unback m (backbone m r)=r := by
  unfold backbone unback
  split_ifs <;> omega

private theorem backbone_unback {m c : Nat} (hc₀ : 0<c) (hc : c<4*m+2) :
    backbone m (unback m c)=c := by
  unfold backbone unback
  split_ifs <;> omega

private theorem bb_inj {m r t : Nat} (hr₀ : 0<r) (hr : r<4*m+2)
    (ht₀ : 0<t) (ht : t<4*m+2) (he : backbone m r=backbone m t) : r=t := by
  have H := congrArg (unback m) he
  rwa [unback_backbone hr₀ hr,unback_backbone ht₀ ht] at H

private theorem mod_two {n x : Nat} (h : x<2*n) : x%n=if x<n then x else x-n := by
  by_cases H : x<n
  · rw [if_pos H,Nat.mod_eq_of_lt H]
  · rw [if_neg H]
    have e : x=(x-n)+n := by omega
    calc
      x%n=((x-n)+n)%n := congrArg (fun i => i%n) e
      _=x-n := by rw [Nat.add_mod,Nat.mod_self,Nat.add_zero,Nat.mod_mod,Nat.mod_eq_of_lt (by omega)]

private theorem size_color {m r : Nat} (hr : r<4*m+2) : r+backbone m r<2*(4*m+2) := by
  unfold backbone
  split <;> omega

theorem backbone_colour_injective {m r t : Nat} (hr₀ : 0<r) (hr : r<4*m+2)
    (ht₀ : 0<t) (ht : t<4*m+2)
    (he : (r+backbone m r)%(4*m+2)=(t+backbone m t)%(4*m+2)) : r=t := by
  rw [mod_two (size_color hr),mod_two (size_color ht)] at he
  unfold backbone at he
  split_ifs at he <;> omega

private theorem backbone_colour_ne_h {m r : Nat} (hr₀ : 0<r) (hr : r<4*m+2) :
    (r+backbone m r)%(4*m+2)≠2*m+1 := by
  rw [mod_two (size_color hr)]
  unfold backbone
  split_ifs <;> omega

/-- If both holes remove one edge of the normalized scaffold, the remaining
edges already solve the two-hole instance. -/
theorem remove_scaffold_edge {m R : Nat} (hm : 0<m) (h₀ : 0<R) (hR : R<4*m+2) :
    Rainbow (2*m+1) 0 R 0 (backbone m R) := by
  let I := {i : Nat // i<4*m+2 ∧ i≠0 ∧ i≠R}
  let col : I → Nat := fun i => backbone m i.val
  refine rainbow_of_index Subtype.val col Subtype.val_injective ?_ ?_ ?_ ?_
  · intro i j he
    exact Subtype.ext (bb_inj (by have := i.property.2.1; omega) i.property.1
      (by have := j.property.2.1; omega) j.property.1 he)
  · intro x
    constructor
    · intro hx
      exact ⟨⟨x,by simpa only [show 2*(2*m+1)=4*m+2 by omega] using hx⟩,rfl⟩
    · rintro ⟨i,rfl⟩
      simpa only [show 2*(2*m+1)=4*m+2 by omega] using i.property
  · intro x
    constructor
    · rintro ⟨hx,hx₀,hxR⟩
      have hx' : x<4*m+2 := by omega
      obtain ⟨hi₀,hi⟩ := unback_bounds (by omega : 0<x) hx'
      have HH := backbone_unback (by omega : 0<x) hx'
      refine ⟨⟨unback m x,hi,by omega,?_⟩,HH⟩
      intro eq
      apply hxR
      exact HH.symm.trans (congrArg (backbone m) eq)
    · rintro ⟨i,rfl⟩
      obtain ⟨H₀,H₁⟩ := backbone_bounds (m:=m) (r:=i.val)
        (by have := i.property.2.1; omega) i.property.1
      change backbone m i.val<2*(2*m+1) ∧ backbone m i.val≠0 ∧ backbone m i.val≠backbone m R
      exact ⟨by omega,Nat.ne_of_gt H₀,fun he => i.property.2.2
        (bb_inj (by have := i.property.2.1; omega) i.property.1 h₀ hR he)⟩
  · intro i j he
    apply Subtype.ext
    change (i.val+backbone m i.val)%(2*(2*m+1))=(j.val+backbone m j.val)%(2*(2*m+1)) at he
    rw [show 2*(2*m+1)=4*m+2 by omega] at he
    exact backbone_colour_injective (by have := i.property.2.1; omega) i.property.1
      (by have := j.property.2.1; omega) j.property.1 he

def turn (m r : Nat) : Nat :=
  if r=m+1 then 3*m+1 else if r=3*m+1 then 3*m+2 else
  if r=3*m+2 then m+2 else if r=m+2 then m+1 else r

def unturn (m r : Nat) : Nat :=
  if r=3*m+1 then m+1 else if r=3*m+2 then 3*m+1 else
  if r=m+2 then 3*m+2 else if r=m+1 then m+2 else r

private theorem turn_bounds {m r : Nat} (hm : 0<m) (hr₀ : 0<r) (hr : r<4*m+2) :
    0<turn m r ∧ turn m r<4*m+2 := by
  unfold turn
  split_ifs <;> omega

private theorem unturn_bounds {m r : Nat} (hm : 0<m) (hr₀ : 0<r) (hr : r<4*m+2) :
    0<unturn m r ∧ unturn m r<4*m+2 := by
  unfold unturn
  split_ifs <;> omega

private theorem unturn_turn {m r : Nat} (hm : 0<m) : unturn m (turn m r)=r := by
  unfold unturn turn
  split_ifs <;> omega

private theorem turn_unturn {m r : Nat} (hm : 0<m) : turn m (unturn m r)=r := by
  unfold unturn turn
  split_ifs <;> omega

def switched (m r : Nat) : Nat := backbone m (turn m r)

private theorem switched_inj {m r t : Nat} (hm : 0<m) (hr₀ : 0<r) (hr : r<4*m+2)
    (ht₀ : 0<t) (ht : t<4*m+2) (he : switched m r=switched m t) : r=t := by
  obtain ⟨h₁,h₂⟩ := turn_bounds hm hr₀ hr
  obtain ⟨h₃,h₄⟩ := turn_bounds hm ht₀ ht
  have eq := congrArg (unturn m) (bb_inj h₁ h₂ h₃ h₄ he)
  rwa [unturn_turn hm,unturn_turn hm] at eq

private theorem switched_at_hole {m : Nat} (hm : 0<m) : switched m (3*m+2)=3*m+2 := by
  unfold switched turn backbone
  split_ifs <;> omega

private theorem raw_colour_expand {m r : Nat} (hm : 0<m) (hr : r<4*m+2) :
    r+switched m r<2*(4*m+2) := by
  unfold switched backbone turn
  split_ifs <;> omega

private theorem colour_rule {m r : Nat} (hm : 0<m) (hr : r<4*m+2) (H : r≠3*m+2) :
    (r+switched m r)%(4*m+2)=
      if r=m+1 then 2*m+1 else if r=m+2 then 1 else if r=3*m+1 then 0 else
        (r+backbone m r)%(4*m+2) := by
  rw [mod_two (raw_colour_expand hm hr),mod_two (size_color hr)]
  unfold switched backbone turn
  split_ifs <;> omega

private theorem baseline_special {m : Nat} (hm : 0<m) :
    (m+1+backbone m (m+1))%(4*m+2)=0 ∧
    (3*m+2+backbone m (3*m+2))%(4*m+2)=1 := by
  constructor
  · have Hr : m+1<4*m+2 := by omega
    rw [mod_two (size_color Hr)]
    unfold backbone
    split_ifs <;> omega
  · have Hr : 3*m+2<4*m+2 := by omega
    rw [mod_two (size_color Hr)]
    unfold backbone
    split_ifs <;> omega

private theorem switched_colour_inj {m r t : Nat} (hm : 0<m)
    (hr₀ : 0<r) (hr : r<4*m+2) (hrh : r≠3*m+2)
    (ht₀ : 0<t) (ht : t<4*m+2) (hth : t≠3*m+2)
    (he : (r+switched m r)%(4*m+2)=(t+switched m t)%(4*m+2)) : r=t := by
  let C := fun x => (x+backbone m x)%(4*m+2)
  have Hs : C (m+1)=0 := (baseline_special hm).1
  have HR : C (3*m+2)=1 := (baseline_special hm).2
  have A (x : Nat) (hx₀ : 0<x) (hx : x<4*m+2) (hh : x≠3*m+2) (hs : x≠m+1) :
      C x≠0 ∧ C x≠1 ∧ C x≠2*m+1 := by
    refine ⟨?_,?_,backbone_colour_ne_h hx₀ hx⟩
    · intro e
      exact hs (backbone_colour_injective hx₀ hx (by omega) (by omega) (e.trans Hs.symm))
    · intro e
      exact hh (backbone_colour_injective hx₀ hx (by omega) (by omega) (e.trans HR.symm))
  rw [colour_rule hm hr hrh,colour_rule hm ht hth] at he
  change (if r=m+1 then 2*m+1 else if r=m+2 then 1 else if r=3*m+1 then 0 else C r) =
    (if t=m+1 then 2*m+1 else if t=m+2 then 1 else if t=3*m+1 then 0 else C t) at he
  split_ifs at he
  all_goals first
    | omega
    | exact backbone_colour_injective hr₀ hr ht₀ ht he
    | exact False.elim ((A r hr₀ hr hrh (by omega)).1 he)
    | exact False.elim ((A r hr₀ hr hrh (by omega)).2.1 he)
    | exact False.elim ((A r hr₀ hr hrh (by omega)).2.2 he)
    | exact False.elim ((A t ht₀ ht hth (by omega)).1 he.symm)
    | exact False.elim ((A t ht₀ ht hth (by omega)).2.1 he.symm)
    | exact False.elim ((A t ht₀ ht hth (by omega)).2.2 he.symm)

/-- The three-row switch for the remaining orientation, with both actual
holes at the high representative h+s. -/
theorem high_equal_rainbow {m : Nat} (hm : 0<m) :
    Rainbow (2*m+1) 0 (3*m+2) 0 (3*m+2) := by
  let I := {i : Nat // i<4*m+2 ∧ i≠0 ∧ i≠3*m+2}
  let col : I → Nat := fun i => switched m i.val
  refine rainbow_of_index Subtype.val col Subtype.val_injective ?_ ?_ ?_ ?_
  · intro i j he
    exact Subtype.ext (switched_inj hm (by have := i.property.2.1; omega) i.property.1
      (by have := j.property.2.1; omega) j.property.1 he)
  · intro x
    constructor
    · intro hx
      exact ⟨⟨x,by simpa only [show 2*(2*m+1)=4*m+2 by omega] using hx⟩,rfl⟩
    · rintro ⟨i,rfl⟩
      simpa only [show 2*(2*m+1)=4*m+2 by omega] using i.property
  · intro x
    constructor
    · rintro ⟨hx,hx₀,hxR⟩
      have hx' : x<4*m+2 := by omega
      obtain ⟨hi₀,hi⟩ := unback_bounds (by omega : 0<x) hx'
      obtain ⟨hj₀,hj⟩ := unturn_bounds hm hi₀ hi
      have HH : switched m (unturn m (unback m x))=x := by
        rw [switched,turn_unturn hm,backbone_unback (by omega : 0<x) hx']
      refine ⟨⟨unturn m (unback m x),hj,by omega,?_⟩,HH⟩
      intro eq
      apply hxR
      exact HH.symm.trans ((congrArg (switched m) eq).trans (switched_at_hole hm))
    · rintro ⟨i,rfl⟩
      obtain ⟨hi₀,hi⟩ := turn_bounds hm (by have := i.property.2.1; omega) i.property.1
      obtain ⟨H₀,H₁⟩ := backbone_bounds hi₀ hi
      change switched m i.val<2*(2*m+1) ∧ switched m i.val≠0 ∧ switched m i.val≠3*m+2
      refine ⟨by unfold switched; omega,by unfold switched; omega,?_⟩
      intro he
      exact i.property.2.2 (switched_inj hm (by have := i.property.2.1; omega) i.property.1
        (by omega) (by omega) (he.trans (switched_at_hole hm).symm))
  · intro i j he
    apply Subtype.ext
    change (i.val+switched m i.val)%(2*(2*m+1))=(j.val+switched m j.val)%(2*(2*m+1)) at he
    rw [show 2*(2*m+1)=4*m+2 by omega] at he
    exact switched_colour_inj hm (by have := i.property.2.1; omega) i.property.1 i.property.2.2
      (by have := j.property.2.1; omega) j.property.1 j.property.2.2 he

#print axioms remove_scaffold_edge
#print axioms high_equal_rainbow

end DensePrime.OddSameDirect
