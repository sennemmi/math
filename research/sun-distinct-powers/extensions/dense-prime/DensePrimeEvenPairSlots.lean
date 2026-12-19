import DensePrimeEvenSameColourPairs
import DensePrimeEvenPairBalance

/-! Exact preimages of odd colour coordinates in the two-block path.
The ordered positions have degree at most two after reduction mod m.
This extracts genuine admissible switches from the cut dichotomy. -/
namespace DensePrime.EvenPairSlots

open DensePrime.EvenSameColourPairs DensePrime.PathBitBalance DensePrime.EvenPairBalance

def Pair (m n i j : Nat) : Prop :=
  OddEdge m n i ∧ OddEdge m n j ∧ i≠j ∧ Nat.ModEq m (coordinate m n i) (coordinate m n j)

def baseline (m n i : Nat) : ZMod 2 :=
  if i=2*n-1 then 0 else if m≤coordinate m n i then 1 else 0

/-- All coordinates except the two displayed missing integers occur. -/
theorem coordinate_onto {m n u : Nat} (hn : 0<n) (hN : n<m)
    (hu : u<2*m-1) (he : u≠2*(m-n)-1) :
    ∃ i, OddEdge m n i ∧ coordinate m n i=u := by
  by_cases H : u<2*(m-n)-1
  · let i := 2*m-2-u
    have hi : 2*n-1< i := by dsimp [i]; omega
    refine ⟨i, ⟨by dsimp [i]; omega, by omega⟩,?_⟩
    rw [coordinate, if_neg (by omega)]
    dsimp [i]
    omega
  · let i := u-2*(m-n)
    have hi : i<2*n-1 := by dsimp [i]; omega
    refine ⟨i, ⟨by omega, by omega⟩,?_⟩
    rw [coordinate, if_pos hi]
    dsimp [i]
    omega

private theorem mod_reduce {m i : Nat} (hi : i<2*m) :
    i%m=if i<m then i else i-m := by
  by_cases h : i<m
  · rw [if_pos h,Nat.mod_eq_of_lt h]
  · rw [if_neg h]
    have hlt : i-m<m := by omega
    have he : i=(i-m)+m := by omega
    calc
      i%m=((i-m)+m)%m := congrArg (fun z => z%m) he
      _=i-m := by rw [Nat.add_mod,Nat.mod_self,Nat.add_zero,Nat.mod_mod,Nat.mod_eq_of_lt hlt]

private theorem peer_relation {m n i j : Nat} (hn : 0<n) (hN : n<m) (h : Pair m n i j) :
    coordinate m n i=coordinate m n j+m ∨ coordinate m n j=coordinate m n i+m := by
  obtain ⟨hi,hj,hne,hmod⟩ := h
  have hi' := (coordinate_range hn hN hi).1
  have hj' := (coordinate_range hn hN hj).1
  have hne' : coordinate m n i≠coordinate m n j := fun hh => hne (coordinate_inj hn hN hi hj hh)
  change (coordinate m n i)%m=(coordinate m n j)%m at hmod
  rw [mod_reduce (by omega : coordinate m n i<2*m),mod_reduce (by omega : coordinate m n j<2*m)] at hmod
  split at hmod <;> split at hmod <;> omega

private theorem symmetric {m n i j : Nat} (h : Pair m n i j) : Pair m n j i :=
  ⟨h.2.1,h.1,h.2.2.1.symm,h.2.2.2.symm⟩

private theorem unique_peer {m n i j k : Nat} (hn : 0<n) (hN : n<m)
    (h : Pair m n i j) (h' : Pair m n i k) : j=k := by
  have hi := (coordinate_range hn hN h.1).1
  have hj := (coordinate_range hn hN h.2.1).1
  have hk := (coordinate_range hn hN h'.2.1).1
  apply coordinate_inj hn hN h.2.1 h'.2.1
  rcases peer_relation hn hN h with H|H <;> rcases peer_relation hn hN h' with K|K <;> omega

private theorem pair_is_switch {m n i j : Nat} (hn : 0<n) (hN : n<m) (h : Pair m n i j) :
    Switch (Pair m n) (2*n-1) (fun a => atom i a+atom j a) := by
  apply pair_atom h.1.2 h.2.1.2 h.2.2.1
  intro x y hh
  by_cases xi : x=i
  · subst x
    exact Or.inl ⟨rfl,unique_peer hn hN hh h⟩
  by_cases xj : x=j
  · subst x
    exact Or.inr (Or.inl ⟨rfl,unique_peer hn hN hh (symmetric h)⟩)
  by_cases yi : y=i
  · subst y
    exact (xj (unique_peer hn hN (symmetric hh) h)).elim
  by_cases yj : y=j
  · subst y
    exact (xi (unique_peer hn hN (symmetric hh) (symmetric h))).elim
  exact Or.inr (Or.inr ⟨⟨xi,xj⟩,yi,yj⟩)

private theorem singleton_is_switch {m n i : Nat} (hi : Alone m n i) :
    Switch (Pair m n) (2*n-1) (atom i) := by
  apply free_atom hi.1.2
  intro j k h
  constructor
  · intro e
    subst j
    exact h.2.2.1 (hi.2 _ h.2.1 h.2.2.2)
  · intro e
    subst k
    exact h.2.2.1 (hi.2 _ h.1 h.2.2.2.symm).symm

/-- The upper coordinate supplies the unique one in every pair. -/
theorem valid_baseline {m n : Nat} (hn : 0<n) (hN : n<m) :
    Valid (Pair m n) (2*n-1) (baseline m n) := by
  refine ⟨by simp [baseline],?_⟩
  intro i j h
  have hi := (coordinate_range hn hN h.1).1
  have hj := (coordinate_range hn hN h.2.1).1
  rcases peer_relation hn hN h with H|H
  · have Hi : m≤coordinate m n i := by omega
    have Hj : ¬m≤coordinate m n j := by omega
    simp [baseline,h.1.2,h.2.1.2,Hi,Hj]
  · have Hi : ¬m≤coordinate m n i := by omega
    have Hj : m≤coordinate m n j := by omega
    simp [baseline,h.1.2,h.2.1.2,Hi,Hj]

/-- The coordinate m-1 is single unless both missing coordinates
are congruent. Its only partner 2m-1 is absent. -/
theorem has_singleton {m n : Nat} (hn : 0<n) (hN : n<m) (hneq : 2*n≠m) :
    ∃ i, Alone m n i := by
  obtain ⟨i,hi,he⟩ := coordinate_onto (u:=m-1) hn hN (by omega) (by omega)
  refine ⟨i,hi,?_⟩
  intro j hj hmod
  by_contra hne
  have hj' := (coordinate_range hn hN hj).1
  have hrel := peer_relation hn hN (show Pair m n i j from ⟨hi,hj,hne,hmod⟩)
  omega

/-- When a singleton exists or the total is compatible, the two-segment
parity requirements have a solution respecting every odd pair and seam. -/
theorem choose_bits {m n c : Nat} (hn : 0<n) (hN : n<m) (hc₀ : 0<c) (hc₁ : c<2*m-1)
    (left right : ZMod 2)
    (hgood : 2*n≠m ∨ left+right=segment 0 c (baseline m n)+segment c (2*m-1) (baseline m n)) :
    ∃ z : Nat → ZMod 2, Valid (Pair m n) (2*n-1) z ∧
      segment 0 c z=left ∧ segment c (2*m-1) z=right := by
  have hf := valid_baseline hn hN
  rcases cut hn hN hc₀ hc₁ with ⟨i,j,hi,hj,hil,hjr,hij⟩ | ⟨i,j,hil,hjr,hi,hj⟩
  · have hpair : Pair m n i j := ⟨hi,hj,by omega,hij⟩
    have hp := pair_is_switch hn hN hpair
    rcases hgood with hneq | hcompat
    · obtain ⟨k,hk⟩ := has_singleton hn hN hneq
      exact crossing_and_singleton hf hp (singleton_is_switch hk) hil hjr hj.1 hk.1.1 left right
    · exact crossing_compatible hf hp hil hjr hj.1 left right hcompat
  · exact two_singletons hf (singleton_is_switch hi) (singleton_is_switch hj) hil hjr hj.1.1 left right

#print axioms coordinate_onto
#print axioms valid_baseline
#print axioms has_singleton
#print axioms choose_bits

end DensePrime.EvenPairSlots
