import DensePrimeEvenModFourWitness

/-! Actual fixed, jumping, and seam witnesses of the mod-four ladder.
A first-layer colour can connect to either incident path triangle;
the seam is a different certificate, not an odd colour label. -/
namespace DensePrime.EvenModFourAnchors

open DensePrime.EvenModFourWitness DensePrime.EvenModFourPath DensePrime.EvenModFourRotation

def firstTag (s N x : Nat) : Nat := ((x+rot s N x)/2)%(2*(s+N))

def LiveFirst (s N r x : Nat) : Prop :=
  x<4*(s+N) ∧ x≠r ∧ rot s N x<4*(s+N)

def HasOut (s N x : Nat) : Prop :=
  x≠0 ∧ (x+next (2*s) (2*N) x)%2≠0

def HasIn (s N x : Nat) : Prop :=
  rot s N x≠4*s ∧ prev (2*s) (2*N) (rot s N x)≠0 ∧
    (rot s N x+prev (2*s) (2*N) (rot s N x))%2≠0

def FirstIn (s N r i j : Nat) : Prop :=
  ∃ x, LiveFirst s N r x ∧ HasIn s N x ∧ (x+rot s N x)%2≠0 ∧
    firstTag s N x=i ∧ inTag s N (rot s N x)=j

def FirstOut (s N r i j : Nat) : Prop :=
  ∃ x, LiveFirst s N r x ∧ HasOut s N x ∧ (x+rot s N x)%2≠0 ∧
    firstTag s N x=i ∧ outTag s N x=j

def SeamIn (s N r i : Nat) : Prop :=
  ∃ x, LiveFirst s N r x ∧ HasOut s N x ∧
    rot s N x=1 ∧ prev (2*s) (2*N) (rot s N x)=4*N+1 ∧ outTag s N x=i

private theorem shift_mod (x m : Nat) : (x+m)%m=x%m := by
  rw [Nat.add_mod x m m,Nat.mod_self,Nat.add_zero,Nat.mod_mod]

private theorem live {s N r x : Nat} (hs : 0<s) (hN : 0<N)
    (hx : x<4*(s+N)) (hr : x≠r) : LiveFirst s N r x :=
  ⟨hx,hr,rotate_lt (by omega : 2*s+2≤2*(s+2*N)) (by omega)
    (by omega : 2*(s+2*N)+1<4*(s+N)) hx⟩

private theorem hOut {s N x : Nat} (hs : 0<s) (hN : 0<N)
    (hx : x<4*(s+N)) (h₀ : x≠0) (hS : x≠4*N+1) : HasOut s N x := by
  refine ⟨h₀,fun H => hS ?_⟩
  have he := (parity_iff (by omega) (by omega) (by omega : x<2*(2*s+2*N)) h₀).mp H
  omega

private theorem hIn {s N x : Nat} (hs : 0<s) (hN : 0<N)
    (hy : rot s N x<4*(s+N)) (hyA : rot s N x≠4*s) (hyS : rot s N x≠1) :
    HasIn s N x := by
  let y := rot s N x
  let z := prev (2*s) (2*N) y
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
  rw [hzy,Nat.add_comm] at hp
  exact ⟨hyA,hz₀,hp⟩

private theorem asRow {s N r i j x : Nat} (H : LiveFirst s N r x)
    (Ho : HasOut s N x) (Hi : HasIn s N x)
    (Hc : (outTag s N x=i ∧ inTag s N (rot s N x)=j) ∨
          (outTag s N x=j ∧ inTag s N (rot s N x)=i)) :
    RowWitness s N r i j :=
  ⟨x,H.1,H.2.1,Ho.1,H.2.2,Hi.1,Hi.2.1,Ho.2,Hi.2.2,Hc⟩

private theorem outEven {s N j : Nat} (hs : 0<s) (hN : 0<N)
    (hj : j<2*(s+N)) (hj₀ : 0<j) :
    outTag s N (2*j)=(if 2*s≤j then 2*j-2*s+1 else 2*j+2*N)%(2*(s+N)) := by
  simpa only [outTag,show 2*s+2*N=2*(s+N) by omega] using
    out_even (a:=2*s) (n:=2*N) (by omega) (by omega) (by omega) hj₀

private theorem inEven {s N j : Nat} (hs : 0<s) (hN : 0<N)
    (hj : j<2*(s+N)) (hjA : j≠2*s) :
    inTag s N (2*j)=(if 2*s<j then 2*j-2*s else 2*j+2*N+1)%(2*(s+N)) := by
  simpa only [inTag,show 2*s+2*N=2*(s+N) by omega] using
    in_even (a:=2*s) (n:=2*N) (by omega) (by omega) (by omega) hjA

private theorem outOdd {s N j : Nat} (hs : 0<s) (hN : 0<N)
    (hj : j<2*(s+N)) (hjN : j≠2*N) :
    outTag s N (2*j+1)=(if j=0 then 2*s-1 else if j<2*N then 2*j+2*s else
      2*j-2*N-1)%(2*(s+N)) := by
  simpa only [outTag,show 2*s+2*N=2*(s+N) by omega] using
    out_odd (a:=2*s) (n:=2*N) (by omega) (by omega) (by omega) hjN

private theorem inOdd {s N j : Nat} (hs : 0<s) (hN : 0<N)
    (hj : j<2*(s+N)) (hj₀ : 0<j) :
    inTag s N (2*j+1)=(if j≤2*N then 2*j+2*s-1 else 2*j-2*N)%(2*(s+N)) := by
  simpa only [inTag,show 2*s+2*N=2*(s+N) by omega] using
    in_odd (a:=2*s) (n:=2*N) (by omega) (by omega) (by omega) hj₀

private theorem high_rotation (s N : Nat) :
    rot s N (2*(s+2*N))=2*(s+2*N)+1 := by simp [rot,rotate]

private theorem low_rotation (s N : Nat) :
    rot s N (2*s+1)=2*s := by
  simp [rot,rotate,show 2*s+1≠2*(s+2*N) by omega]

private theorem jump_rotation {s N j : Nat} (h₁ : s≤j) (h₂ : j<s+2*N) :
    rot s N (2*j)=2*(j+1) := by
  have hA : 2*j≠2*s+1 := by omega
  have hU : 2*j≠2*(s+2*N) := by omega
  have he : evenChain (2*s) (2*(s+2*N)) (2*j) := by unfold evenChain; omega
  simp only [rot,rotate,if_neg hA,if_neg hU,if_pos he] <;> omega

/-- Fixed back edge from the high end of the first-layer rotation. -/
theorem back_anchor {s N r : Nat} (hs : 0<s) (hN : 0<N)
    (hr : r<2*s ∨ 2*(s+2*N)+1<r) :
    FirstIn s N r (E s N N) (E s N 0) := by
  let x := 2*(s+2*N)
  have hrot : rot s N x=x+1 := high_rotation s N
  have H : LiveFirst s N r x := live hs hN (by dsimp [x]; omega) (by dsimp [x]; omega)
  refine ⟨x,H,hIn hs hN H.2.2 (by rw [hrot]; dsimp [x]; omega)
    (by rw [hrot]; dsimp [x]; omega),by rw [hrot]; dsimp [x]; omega,?_,?_⟩
  · unfold firstTag E
    rw [hrot,show (x+(x+1))/2=2*N+2*(s+N) by dsimp [x]; omega,shift_mod]
  · rw [hrot]
    change inTag s N (2*(s+2*N)+1)=_
    rw [inOdd hs hN (by omega) (by omega),if_neg (show ¬s+2*N≤2*N by omega),E]
    rw [show 2*(s+2*N)-2*N=2*(s+N) by omega,Nat.mod_self] <;> simp

/-- Fixed middle edge from the low crossing of the first rotation. -/
theorem middle_anchor {s N r : Nat} (hs : 0<s) (hN : 0<N) (hr : r%2=0) :
    FirstIn s N r (E s N s) (O s N 0) := by
  let x := 2*s+1
  have hrot : rot s N x=2*s := low_rotation s N
  have H : LiveFirst s N r x := live hs hN (by dsimp [x]; omega) (by dsimp [x]; omega)
  refine ⟨x,H,hIn hs hN H.2.2 (by rw [hrot]; omega)
    (by rw [hrot]; omega),by rw [hrot]; dsimp [x]; omega,?_,?_⟩
  · unfold firstTag E
    rw [hrot,show (x+2*s)/2=2*s by dsimp [x]; omega]
  · rw [hrot,inEven hs hN (by omega) (by omega : s≠2*s),if_neg (show ¬2*s<s by omega),O]
    rw [show 2*s+2*N+1=1+2*(s+N) by omega,shift_mod]

/-- The same first-layer crossing attaches to its outgoing triangle
when the low odd index lies strictly before the path seam. -/
theorem long_anchor {s N r : Nat} (hs : 0<s) (hN : 0<N) (hr : r%2=0) (hl : s<2*N) :
    FirstOut s N r (E s N s) (E s N (2*s)) := by
  let x := 2*s+1
  have hrot : rot s N x=2*s := low_rotation s N
  have H : LiveFirst s N r x := live hs hN (by dsimp [x]; omega) (by dsimp [x]; omega)
  refine ⟨x,H,hOut hs hN H.1 (by dsimp [x]; omega) (by dsimp [x]; omega),
    by rw [hrot]; dsimp [x]; omega,?_,?_⟩
  · unfold firstTag E
    rw [hrot,show (x+2*s)/2=2*s by dsimp [x]; omega]
  · change outTag s N (2*s+1)=_
    rw [outOdd hs hN (by omega) (by omega : s≠2*N),if_neg (by omega : s≠0),if_pos hl,E]
    rw [show 2*s+2*s=2*(2*s) by omega]

/-- Right bridge through the first odd row after the path seam. -/
theorem right_short {s N r : Nat} (hs : 0<s) (hN : 0<N) (hr : r%2=0) (hl : s≤2*N) :
    RowWitness s N r (O s N N) (O s N (N-1)) := by
  let x := 2*(2*N+1)+1
  have hrot : rot s N x=2*(2*N)+1 := by
    have hU : x≠2*(s+2*N) := by dsimp [x]; omega
    have hA : x≠2*s+1 := by dsimp [x]; omega
    have he : ¬evenChain (2*s) (2*(s+2*N)) x := by unfold evenChain; dsimp [x]; omega
    have ho : oddChain (2*s) (2*(s+2*N)) x := by unfold oddChain; dsimp [x]; omega
    simp only [rot,rotate,if_neg hU,if_neg hA,if_neg he,if_pos ho] <;> dsimp [x] <;> omega
  have H : LiveFirst s N r x := live hs hN (by dsimp [x]; omega) (by dsimp [x]; omega)
  refine asRow H (hOut hs hN H.1 (by dsimp [x]; omega) (by dsimp [x]; omega))
    (hIn hs hN H.2.2 (by rw [hrot]; omega) (by rw [hrot]; omega)) (Or.inl ⟨?_,?_⟩)
  · change outTag s N (2*(2*N+1)+1)=_
    rw [outOdd hs hN (by omega) (by omega : 2*N+1≠2*N),
      if_neg (by omega : 2*N+1≠0),if_neg (by omega : ¬2*N+1<2*N),O]
    rw [show 2*(2*N+1)-2*N-1=2*N+1 by omega]
  · rw [hrot,inOdd hs hN (by omega) (by omega : 0<2*N),if_pos (le_refl _),O]
    rw [show 2*(2*N)+2*s-1=(2*(N-1)+1)+2*(s+N) by omega,shift_mod]

/-- The jump rungs include the steep-case right bridge at index N. -/
theorem jump {s N r i : Nat} (hs : 0<s) (hN : 0<N) (hi : i+1<s) (hi' : i<2*N)
    (hr : r<2*s ∨ 2*(s+2*N)+1<r) :
    RowWitness s N r (E s N i) (O s N (i+1)) := by
  let j := s+i
  let x := 2*j
  have hrot : rot s N x=2*(j+1) := jump_rotation (by dsimp [j]; omega) (by dsimp [j]; omega)
  have H : LiveFirst s N r x := live hs hN (by dsimp [x,j]; omega) (by dsimp [x,j]; omega)
  refine asRow H (hOut hs hN H.1 (by dsimp [x,j]; omega) (by dsimp [x]; omega))
    (hIn hs hN H.2.2 (by rw [hrot]; dsimp [j]; omega)
      (by rw [hrot]; omega)) (Or.inl ⟨?_,?_⟩)
  · change outTag s N (2*j)=_
    rw [outEven hs hN (by dsimp [j]; omega) (by dsimp [j]; omega),
      if_neg (by dsimp [j]; omega),E]
    rw [show 2*j+2*N=2*i+2*(s+N) by dsimp [j]; omega,shift_mod]
  · rw [hrot,inEven hs hN (by dsimp [j]; omega) (by dsimp [j]; omega),
      if_neg (by dsimp [j]; omega),O]
    rw [show 2*(j+1)+2*N+1=(2*(i+1)+1)+2*(s+N) by dsimp [j]; omega,shift_mod]

theorem right_steep {s N r : Nat} (hs : 0<s) (hN : 0<N) (hl : 2*N<s)
    (hr : r<2*s ∨ 2*(s+2*N)+1<r) :
    RowWitness s N r (E s N N) (O s N (N+1)) :=
  jump hs hN (by omega) (by omega) hr

/-- The seam is the incoming triangle at column 1, whereas its companion
outgoing triangle at row 1 has the actual odd colour O_(s−1). -/
theorem seam_anchor {s N r : Nat} (hs : 0<s) (hN : 0<N) (hr : r%2=0) :
    SeamIn s N r (O s N (s-1)) := by
  have hrot : rot s N 1=1 := rotate_outside (Or.inl (by omega))
  have H : LiveFirst s N r 1 := live hs hN (by omega) (by omega)
  refine ⟨1,H,hOut hs hN H.1 (by omega) (by omega),hrot,?_,?_⟩
  · rw [hrot]
    have h : 1≠2*(2*s) := by omega
    simp [prev,h] <;> omega
  · change outTag s N (2*0+1)=_
    rw [outOdd hs hN (by omega) (by omega : 0≠2*N),if_pos rfl,O]
    rw [show 2*s-1=2*(s-1)+1 by omega]

#print axioms back_anchor
#print axioms middle_anchor
#print axioms long_anchor
#print axioms right_short
#print axioms jump
#print axioms right_steep
#print axioms seam_anchor

end DensePrime.EvenModFourAnchors
