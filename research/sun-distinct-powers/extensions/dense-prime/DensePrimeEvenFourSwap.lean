import DensePrimeEvenBackbone

/-! Four-row switch for the normalized odd-s branch of the even-base
equal-unit construction. Oddness is only needed for unit scaling. -/
namespace DensePrime.EvenFourSwap

open DensePrime.PathSlots DensePrime.TwoHoleTransport DensePrime.EvenBackbone

def turn (s r : Nat) : Nat :=
  if r=s+2 then 3*s+2 else if r=3*s+2 then 3*s+1 else
  if r=3*s+1 then s else if r=s then s+3 else if r=s+3 then s+2 else r

def unturn (s r : Nat) : Nat :=
  if r=3*s+2 then s+2 else if r=3*s+1 then 3*s+2 else
  if r=s then 3*s+1 else if r=s+3 then s else if r=s+2 then s+3 else r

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

private theorem turn_bounds {s r : Nat} (hs : 3≤s) (hr₀ : 0<r) (hr : r<4*s) :
    0<turn s r ∧ turn s r<4*s := by
  unfold turn
  split_ifs <;> omega

private theorem unturn_bounds {s r : Nat} (hs : 3≤s) (hr₀ : 0<r) (hr : r<4*s) :
    0<unturn s r ∧ unturn s r<4*s := by
  unfold unturn
  split_ifs <;> omega

private theorem unturn_turn {s r : Nat} (hs : 3≤s) : unturn s (turn s r)=r := by
  unfold unturn turn
  split_ifs <;> omega

private theorem turn_unturn {s r : Nat} (hs : 3≤s) : turn s (unturn s r)=r := by
  unfold unturn turn
  split_ifs <;> omega

def switched (s r : Nat) : Nat := backbone (2*s) (turn s r)

private theorem switched_inj {s r t : Nat} (hs : 3≤s) (hr₀ : 0<r) (hr : r<4*s)
    (ht₀ : 0<t) (ht : t<4*s) (he : switched s r=switched s t) : r=t := by
  obtain ⟨h₁,h₂⟩ := turn_bounds hs hr₀ hr
  obtain ⟨h₃,h₄⟩ := turn_bounds hs ht₀ ht
  have eq := congrArg (unturn s) (bb_inj (h:=2*s) h₁ (by omega) h₃ (by omega) he)
  rwa [unturn_turn hs,unturn_turn hs] at eq

private theorem switched_at_hole {s : Nat} (hs : 3≤s) : switched s (s+2)=s+2 := by
  unfold switched turn backbone
  split_ifs <;> omega

private theorem raw_colour_expand {s r : Nat} (hs : 3≤s) (hr : r<4*s) :
    r+switched s r<2*(4*s) := by
  unfold switched backbone turn
  split_ifs <;> omega

private theorem colour_rule {s r : Nat} (hs : 3≤s) (hr : r<4*s) (H : r≠s+2) :
    (r+switched s r)%(4*s)=
      if r=3*s+2 then 3 else if r=3*s+1 then 2*s else
      if r=s then 2 else if r=s+3 then 4 else
        (r+backbone (2*s) r)%(4*s) := by
  have hb := size_color (h:=2*s) (r:=r) (by omega)
  have hb' : r + backbone (2*s) r < 2*(4*s) := by omega
  rw [mod_two (raw_colour_expand hs hr),mod_two hb']
  unfold switched backbone turn
  split_ifs <;> omega

private theorem old_colours {s : Nat} (hs : 3≤s) :
    (3*s+1+backbone (2*s) (3*s+1))%(4*s)=2 ∧
    (s+2+backbone (2*s) (s+2))%(4*s)=3 ∧
    (3*s+2+backbone (2*s) (3*s+2))%(4*s)=4 := by
  have h (r : Nat) (hr : r<4*s) : r+backbone (2*s) r<2*(4*s) := by
    have := size_color (h:=2*s) (r:=r) (by omega)
    omega
  rw [mod_two (h (3*s+1) (by omega)), mod_two (h (s+2) (by omega)),
    mod_two (h (3*s+2) (by omega))]
  unfold backbone
  split_ifs <;> omega

private theorem switched_colour_inj {s r t : Nat} (hs : 3≤s)
    (hr₀ : 0<r) (hr : r<4*s) (hrh : r≠s+2)
    (ht₀ : 0<t) (ht : t<4*s) (hth : t≠s+2)
    (he : (r+switched s r)%(4*s)=(t+switched s t)%(4*s)) : r=t := by
  let C := fun x => (x+backbone (2*s) x)%(4*s)
  have old_inj (u v : Nat) (hu₀ : 0<u) (hu : u<4*s) (hv₀ : 0<v) (hv : v<4*s)
      (h : C u=C v) : u=v := by
    apply backbone_colour_injective (h:=2*s) hu₀ (by omega) hv₀ (by omega)
    simpa only [show 2*(2*s)=4*s by omega] using h
  have A (x : Nat) (hx₀ : 0<x) (hx : x<4*s) (hh : x≠s+2)
      (h₁ : x≠3*s+1) (h₂ : x≠3*s+2) :
      C x≠2 ∧ C x≠3 ∧ C x≠4 ∧ C x≠2*s := by
    obtain ⟨e₂,e₃,e₄⟩ := old_colours hs
    refine ⟨?_,?_,?_,?_⟩
    · intro e
      exact h₁ (old_inj x (3*s+1) hx₀ hx (by omega) (by omega) (e.trans e₂.symm))
    · intro e
      exact hh (old_inj x (s+2) hx₀ hx (by omega) (by omega) (e.trans e₃.symm))
    · intro e
      exact h₂ (old_inj x (3*s+2) hx₀ hx (by omega) (by omega) (e.trans e₄.symm))
    · simpa only [show 2*(2*s)=4*s by omega] using
        backbone_colour_ne_h (h:=2*s) hx₀ (by omega)
  rw [colour_rule hs hr hrh,colour_rule hs ht hth] at he
  change (if r=3*s+2 then 3 else if r=3*s+1 then 2*s else
      if r=s then 2 else if r=s+3 then 4 else C r) =
    (if t=3*s+2 then 3 else if t=3*s+1 then 2*s else
      if t=s then 2 else if t=s+3 then 4 else C t) at he
  split_ifs at he
  all_goals first
    | omega
    | exact old_inj r t hr₀ hr ht₀ ht he
    | exact False.elim ((A r hr₀ hr hrh (by omega) (by omega)).1 he)
    | exact False.elim ((A r hr₀ hr hrh (by omega) (by omega)).2.1 he)
    | exact False.elim ((A r hr₀ hr hrh (by omega) (by omega)).2.2.1 he)
    | exact False.elim ((A r hr₀ hr hrh (by omega) (by omega)).2.2.2 he)
    | exact False.elim ((A t ht₀ ht hth (by omega) (by omega)).1 he.symm)
    | exact False.elim ((A t ht₀ ht hth (by omega) (by omega)).2.1 he.symm)
    | exact False.elim ((A t ht₀ ht hth (by omega) (by omega)).2.2.1 he.symm)
    | exact False.elim ((A t ht₀ ht hth (by omega) (by omega)).2.2.2 he.symm)

/-- The four-row switch gives the normalized board with duplicate hole
s+2. The board itself works for every s≥3. -/
theorem four_swap_rainbow {s : Nat} (hs : 3≤s) :
    Rainbow (2*s) 0 (s+2) 0 (s+2) := by
  let I := {i : Nat // i<4*s ∧ i≠0 ∧ i≠s+2}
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
      change switched s i.val<2*(2*s) ∧ switched s i.val≠0 ∧ switched s i.val≠s+2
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

#print axioms four_swap_rainbow

end DensePrime.EvenFourSwap
