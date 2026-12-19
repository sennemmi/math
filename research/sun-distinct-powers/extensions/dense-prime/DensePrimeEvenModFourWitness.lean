import DensePrimeEvenModFourPath
import DensePrimeEvenModFourRotation

/-! Concrete first-layer row witnesses for the two kinds of rungs of the
mod-four ladder. The labels are computed from actual path triangles,
not supplied as connectivity hypotheses. -/
namespace DensePrime.EvenModFourWitness

open DensePrime.EvenModFourPath DensePrime.EvenModFourRotation

def rot (s N x : Nat) : Nat := rotate (2*s) (2*(s+2*N)) x
def outTag (s N x : Nat) : Nat := ((x+next (2*s) (2*N) x)/2)%(2*(s+N))
def inTag (s N y : Nat) : Nat := ((y+prev (2*s) (2*N) y)/2)%(2*(s+N))
def E (s N i : Nat) : Nat := (2*i)%(2*(s+N))
def O (s N i : Nat) : Nat := (2*i+1)%(2*(s+N))

/-- One real first-layer row attaches the two actual second-layer
triangles at its row and at its rotated column. Both labels are odd
colours, and the two witness triangles are not artificial closing edges. -/
def RowWitness (s N r i j : Nat) : Prop :=
  ∃ x : Nat, x<4*(s+N) ∧ x≠r ∧ x≠0 ∧
  rot s N x<4*(s+N) ∧ rot s N x≠4*s ∧
  prev (2*s) (2*N) (rot s N x)≠0 ∧
  (x+next (2*s) (2*N) x)%2≠0 ∧
  (rot s N x+prev (2*s) (2*N) (rot s N x))%2≠0 ∧
  ((outTag s N x=i ∧ inTag s N (rot s N x)=j) ∨
   (outTag s N x=j ∧ inTag s N (rot s N x)=i))

private theorem shift_mod (x m : Nat) : (x+m)%m=x%m := by
  rw [Nat.add_mod x m m,Nat.mod_self,Nat.add_zero,Nat.mod_mod]

private theorem make {s N r i j x : Nat} (hs : 0<s) (hN : 0<N)
    (hx : x<4*(s+N)) (hr : x≠r) (hx₀ : x≠0) (hxS : x≠4*N+1)
    (hyA : rot s N x≠4*s) (hyS : rot s N x≠1)
    (ht : (outTag s N x=i ∧ inTag s N (rot s N x)=j) ∨
          (outTag s N x=j ∧ inTag s N (rot s N x)=i)) :
    RowWitness s N r i j := by
  let y := rot s N x
  let z := prev (2*s) (2*N) y
  have hy : y<4*(s+N) := rotate_lt
    (by omega : 2*s+2≤2*(s+2*N)) (by omega)
    (by omega : 2*(s+2*N)+1<4*(s+N)) hx
  have hz : z<2*(2*s+2*N) := prev_lt (by omega) (by omega) (by omega)
  have hzy : next (2*s) (2*N) z=y := next_prev (by omega) (by omega) (by omega)
  have hz₀ : z≠0 := by
    intro h
    apply hyA
    rw [h,next_zero] at hzy
    change 2*(2*s)=rot s N x at hzy
    rw [←hzy] <;> omega
  have hzS : z≠2*(2*N)+1 := by
    intro h
    apply hyS
    rw [h,seam (by omega : 0<2*s) (by omega : 0<2*N)] at hzy
    exact hzy.symm
  have hp : (z+next (2*s) (2*N) z)%2≠0 := fun H =>
    hzS ((parity_iff (by omega) (by omega) hz hz₀).mp H)
  have hp' : (y+z)%2≠0 := by
    rw [hzy,Nat.add_comm] at hp
    exact hp
  refine ⟨x,hx,hr,hx₀,hy,hyA,hz₀,?_,hp',ht⟩
  intro H
  apply hxS
  have he := (parity_iff (by omega) (by omega) (by omega : x<2*(2*s+2*N)) hx₀).mp H
  omega

private theorem outE {s N j : Nat} (hs : 0<s) (hN : 0<N)
    (hj : j<2*(s+N)) (hj₀ : 0<j) :
    outTag s N (2*j)=(if 2*s≤j then 2*j-2*s+1 else 2*j+2*N)%(2*(s+N)) := by
  simpa only [outTag,show 2*s+2*N=2*(s+N) by omega] using
    out_even (a:=2*s) (n:=2*N) (by omega) (by omega) (by omega) hj₀

private theorem inE {s N j : Nat} (hs : 0<s) (hN : 0<N)
    (hj : j<2*(s+N)) (hjA : j≠2*s) :
    inTag s N (2*j)=(if 2*s<j then 2*j-2*s else 2*j+2*N+1)%(2*(s+N)) := by
  simpa only [inTag,show 2*s+2*N=2*(s+N) by omega] using
    in_even (a:=2*s) (n:=2*N) (by omega) (by omega) (by omega) hjA

private theorem outO {s N j : Nat} (hs : 0<s) (hN : 0<N)
    (hj : j<2*(s+N)) (hjN : j≠2*N) :
    outTag s N (2*j+1)=(if j=0 then 2*s-1 else if j<2*N then 2*j+2*s else
      2*j-2*N-1)%(2*(s+N)) := by
  simpa only [outTag,show 2*s+2*N=2*(s+N) by omega] using
    out_odd (a:=2*s) (n:=2*N) (by omega) (by omega) (by omega) hjN

private theorem inO {s N j : Nat} (hs : 0<s) (hN : 0<N)
    (hj : j<2*(s+N)) (hj₀ : 0<j) :
    inTag s N (2*j+1)=(if j≤2*N then 2*j+2*s-1 else 2*j-2*N)%(2*(s+N)) := by
  simpa only [inTag,show 2*s+2*N=2*(s+N) by omega] using
    in_odd (a:=2*s) (n:=2*N) (by omega) (by omega) (by omega) hj₀

private theorem rot_even_inner {s N j : Nat} (h₁ : s≤j) (h₂ : j<s+2*N) :
    rot s N (2*j)=2*(j+1) := by
  have hA : 2*j≠2*s+1 := by omega
  have hU : 2*j≠2*(s+2*N) := by omega
  have he : evenChain (2*s) (2*(s+2*N)) (2*j) := by
    unfold evenChain
    omega
  simp only [rot,rotate,if_neg hA,if_neg hU,if_pos he] <;> omega

/-- Initial half-rungs, using the high odd rows outside the rotation. -/
theorem half_high_odd {s N r i : Nat} (hs : 0<s) (hN : 0<N) (hi : i+1<s)
    (hr : r%2=0) : RowWitness s N r (O s N i) (E s N (i+1)) := by
  let j := s+2*N+i+1
  have hj : j<2*(s+N) := by dsimp [j]; omega
  have hbig : 2*N<j := by dsimp [j]; omega
  have hpos : 0<j := by omega
  have hrot : rot s N (2*j+1)=2*j+1 :=
    rotate_outside (Or.inr (by dsimp [j]; omega))
  refine make (x:=2*j+1) hs hN (by omega) (by omega) (by omega) (by omega)
    (by rw [hrot]; omega) (by rw [hrot]; omega) ?_
  left
  rw [hrot]
  constructor
  · rw [outO hs hN hj (by omega),if_neg (by omega),if_neg (by omega),O]
    rw [show 2*j-2*N-1=(2*i+1)+2*(s+N) by dsimp [j]; omega,shift_mod]
  · rw [inO hs hN hj hpos,if_neg (by omega),E]
    rw [show 2*j-2*N=2*(i+1)+2*(s+N) by dsimp [j]; omega,shift_mod]

/-- Middle half-rungs using the even chain of the actual rotation. -/
theorem half_mid_even {s N r i : Nat} (hs : 0<s) (hN : 0<N) (hi : s≤ i)
    (hi' : i<2*N) (hr : ∀ j, 2*s≤j → j<s+2*N → 2*j≠r) :
    RowWitness s N r (O s N i) (E s N (i+1)) := by
  let j := s+i
  have j0 : 2*s≤j := by dsimp [j]; omega
  have j1 : j<s+2*N := by dsimp [j]; omega
  have hrot : rot s N (2*j)=2*(j+1) := rot_even_inner (by omega) j1
  refine make (x:=2*j) hs hN (by omega) (hr j j0 j1) (by omega) (by omega)
    (by rw [hrot]; omega) (by rw [hrot]; omega) ?_
  left
  rw [hrot]
  constructor
  · rw [outE hs hN (by omega) (by omega),if_pos j0,O]
    rw [show 2*j-2*s+1=2*i+1 by dsimp [j]; omega]
  · rw [inE hs hN (by omega) (by omega),if_pos (by omega),E]
    rw [show 2*(j+1)-2*s=2*(i+1) by dsimp [j]; omega]

/-- The alternate middle half-rungs use low odd rows left unchanged
by the rotation; their actual incoming/outgoing labels swap order. -/
theorem half_mid_odd {s N r i : Nat} (hs : 0<s) (hN : 0<N) (hi : s≤ i)
    (his : i+1<2*s) (hiN : i+1<s+2*N) (hr : r%2=0) :
    RowWitness s N r (O s N i) (E s N (i+1)) := by
  let j := i-s+1
  have hj : 0<j ∧ j<s ∧ j<2*N := by dsimp [j]; omega
  have hrot : rot s N (2*j+1)=2*j+1 :=
    rotate_outside (Or.inl (by omega))
  refine make (x:=2*j+1) hs hN (by omega) (by omega) (by omega) (by omega)
    (by rw [hrot]; omega) (by rw [hrot]; omega) ?_
  right
  rw [hrot]
  constructor
  · rw [outO hs hN (by omega) (by omega),if_neg (by omega),if_pos hj.2.2,E]
    rw [show 2*j+2*s=2*(i+1) by dsimp [j]; omega]
  · rw [inO hs hN (by omega) hj.1,if_pos (by omega),O]
    rw [show 2*j+2*s-1=2*i+1 by dsimp [j]; omega]

/-- Every used half-rung in the full canonical index interval. The
omitted projected anchor is even and outside the rotated interval. -/
theorem half {s N r i : Nat} (hs : 0<s) (hN : 0<N) (hi : i<s+N)
    (hskip : i+1≠s) (hr : r%2=0)
    (hrout : r<2*s ∨ 2*(s+2*N)+1<r) :
    RowWitness s N r (O s N i) (E s N (i+1)) := by
  by_cases h : i+1<s
  · exact half_high_odd hs hN h hr
  have hi₀ : s≤ i := by omega
  by_cases hh : i<2*N
  · exact half_mid_even hs hN hi₀ hh (fun j hj hj' => by omega)
  · exact half_mid_odd hs hN hi₀ (by omega) (by omega) hr

/-- Lower straight rungs, using even rows strictly below the rotation. -/
theorem straight_low {s N r i : Nat} (hs : 0<s) (hN : 0<N) (hi : N< i)
    (hi' : i<s+N) (hr : ∀ j, 0<j → j<s → 2*j≠r) :
    RowWitness s N r (E s N i) (O s N i) := by
  let j := i-N
  have j0 : 0<j := by dsimp [j]; omega
  have j1 : j<s := by dsimp [j]; omega
  have hrot : rot s N (2*j)=2*j := rotate_outside (Or.inl (by omega))
  refine make (x:=2*j) hs hN (by omega) (hr j j0 j1) (by omega) (by omega)
    (by rw [hrot]; omega) (by rw [hrot]; omega) ?_
  left
  rw [hrot]
  constructor
  · rw [outE hs hN (by omega) j0,if_neg (by omega),E]
    rw [show 2*j+2*N=2*i by dsimp [j]; omega]
  · rw [inE hs hN (by omega) (by omega),if_neg (by omega),O]
    rw [show 2*j+2*N+1=2*i+1 by dsimp [j]; omega]

/-- Upper straight rungs: the only forbidden even rows are the omitted
first-layer anchor and the second layer's missing column 4s. -/
theorem straight_high {s N r i : Nat} (hs : 0<s) (hN : 0<N) (hi : 2*N< i)
    (hi' : i<s+2*N) (ha : i≠s) (hr : 2*(s+i)≠r) :
    RowWitness s N r (E s N i) (O s N i) := by
  let j := s+i
  have hj : j<2*(s+N) := by dsimp [j]; omega
  have j0 : 0<j := by omega
  have js : j≠2*s := by dsimp [j]; omega
  have hrot : rot s N (2*j)=2*j := rotate_outside (Or.inr (by dsimp [j]; omega))
  refine make (x:=2*j) hs hN (by omega) hr (by omega) (by omega)
    (by rw [hrot]; omega) (by rw [hrot]; omega) ?_
  rw [hrot]
  by_cases h : j<2*s
  · left
    constructor
    · rw [outE hs hN hj j0,if_neg (by omega),E]
      rw [show 2*j+2*N=2*i+2*(s+N) by dsimp [j]; omega,shift_mod]
    · rw [inE hs hN hj js,if_neg (by omega),O]
      rw [show 2*j+2*N+1=(2*i+1)+2*(s+N) by dsimp [j]; omega,shift_mod]
  · right
    constructor
    · rw [outE hs hN hj j0,if_pos (by omega),O]
      rw [show 2*j-2*s+1=2*i+1 by dsimp [j]; omega]
    · rw [inE hs hN hj js,if_pos (by omega),E]
      rw [show 2*j-2*s=2*i by dsimp [j]; omega]

#print axioms half_high_odd
#print axioms half_mid_even
#print axioms half_mid_odd
#print axioms half
#print axioms straight_low
#print axioms straight_high

end DensePrime.EvenModFourWitness
