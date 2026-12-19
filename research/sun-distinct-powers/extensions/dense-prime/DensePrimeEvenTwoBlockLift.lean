import DensePrimeSameParityPath
import DensePrimeEvenSeamChoice
import DensePrimeEvenPairSlots
import DensePrimeZeroSeamLift

/-! Actual even-base matching from the two-block path. The open case
(two singleton odd labels) is unconditional once the seam is zero.
The half-length case exposes exactly one total carry/bit condition. -/
namespace DensePrime.EvenTwoBlockLift

open DensePrime.BinaryCarry DensePrime.LiftRealization DensePrime.PathPhases
open DensePrime.PathBitBalance DensePrime.PathSlots
open DensePrime.EvenSameColourPairs DensePrime.EvenPairSlots

def shifted (m a b x j : Nat) : Nat := (SameParityPath.vertex m a b j+x)%(2*m)
def carryBit (m a b x j : Nat) : ZMod 2 :=
  bitVal (carry (2*m) (shifted m a b x j) (shifted m a b x (j+1)))
def label (m a b x j : Nat) : Nat :=
  if j=2*(m-a)-1 then 0 else 2*((coordinate m (m-a) j+(b+x+m-a))%m)+1

private theorem shift_mod (m x : Nat) : (x+m)%m=x%m := by
  rw [Nat.add_mod,Nat.mod_self,Nat.add_zero,Nat.mod_mod]

private theorem mult_two (m u : Nat) (hm : 0<m) (e : Nat) (he : e<2) :
    (2*u+e)%(2*m)=2*(u%m)+e := by
  have H := (Nat.ModEq.mul_left' 2 (Nat.mod_modEq u m).symm).add_right e
  change (2*u+e)%(2*m)=(2*(u%m)+e)%(2*m) at H
  have hu := Nat.mod_lt u hm
  exact H.trans (Nat.mod_eq_of_lt (by omega : 2*(u%m)+e<2*m))

private theorem shifted_sum (m a b x j : Nat) :
    (shifted m a b x j+shifted m a b x (j+1))%(2*m)=
      (((SameParityPath.vertex m a b j+SameParityPath.vertex m a b (j+1))%(2*m))+2*x)%(2*m) := by
  unfold shifted
  let L := SameParityPath.vertex m a b j
  let R := SameParityPath.vertex m a b (j+1)
  have he : L+x+(R+x)=(L+R)+2*x := by omega
  change ((L+x)%(2*m)+(R+x)%(2*m))%(2*m)=((L+R)%(2*m)+2*x)%(2*m)
  rw [←Nat.add_mod (L+x) (R+x) (2*m),he]
  have h := (Nat.mod_modEq (L+R) (2*m)).symm.add_right (2*x)
  exact h

/-- Exact shifted colour formula, including reduction of the unique seam. -/
theorem label_correct {m a b x j : Nat} (ha₀ : 0<a) (ha : a<m)
    (hs : EvenSeamChoice.Seam m (m-a) x b) (hj : j<2*m-1) :
    (shifted m a b x j+shifted m a b x (j+1))%(2*m)=label m a b x j := by
  let n := m-a
  have hpos : 0<m := by omega
  rw [shifted_sum]
  by_cases he : j=2*n-1
  · have hn : 0<n := by dsimp [n]; omega
    rw [he,show 2*n-1+1=2*n by omega,SameParityPath.seam_colour (m:=m) (a:=a) (b:=b) ha₀ ha]
    simp only [label, show 2*(m-a)-1=2*n-1 by rfl, if_pos rfl]
    change (2*((2*b+n-1)%m)+2*x)%(2*m)=0
    rw [show 2*((2*b+n-1)%m)+2*x=2*(((2*b+n-1)%m)+x)+0 by omega,
      mult_two m _ hpos 0 (by omega),add_zero]
    have h := (Nat.mod_modEq (2*b+n-1) m).add_right x
    change (((2*b+n-1)%m)+x)%m=(2*b+n-1+x)%m at h
    have h' : (2*b+n-1+x)%m=0 := by
      rw [show 2*b+n-1+x=2*b+(n-1+x) by dsimp [n]; omega]
      exact hs
    rw [h,h',Nat.mul_zero]
  · have hne : j≠2*(m-a)-1 := he
    unfold label
    rw [if_neg hne]
    have hlin (w u : Nat) (H : Nat.ModEq m (w+x) u) :
        (2*(w%m)+1+2*x)%(2*m)=2*(u%m)+1 := by
      rw [show 2*(w%m)+1+2*x=2*(w%m+x)+1 by omega,mult_two m _ hpos 1 (by omega)]
      have E := ((Nat.mod_modEq w m).add_right x).trans H
      change (w%m+x)%m=u%m at E
      rw [E]
    by_cases hfirst : j+1<2*n
    · have H : j<2*(m-a)-1 := by dsimp [n] at hfirst; omega
      rw [SameParityPath.first_block_colours (b:=b) ha hfirst,coordinate,if_pos H]
      apply hlin
      have F : 2*(m-(m-a))+j+(b+x+m-a)=(a+b+j+x)+m := by omega
      rw [F]
      change (a+b+j+x)%m=((a+b+j+x)+m)%m
      rw [shift_mod]
    · have hge : 2*n≤j := by dsimp [n] at *; omega
      let i := j-2*n
      have hi : j=2*n+i := by dsimp [i]; omega
      have hi' : i+1<2*a := by dsimp [n] at *; omega
      rw [show (SameParityPath.vertex m a b j+SameParityPath.vertex m a b (j+1))%(2*m)=
        2*((a+b+2*m-2-i)%m)+1 by
          rw [hi]; exact SameParityPath.second_block_colours (b:=b) ha₀ ha hi']
      rw [coordinate,if_neg (by dsimp [n] at hge; omega)]
      apply hlin
      have F : a+b+2*m-2-i+x=(2*m-2-j+(b+x+m-a))+m := by dsimp [n] at *; omega
      rw [F]
      change (_+m)%m=_%m
      rw [shift_mod]

private theorem segment_plus (a b : Nat) (f g : Nat → ZMod 2) :
    segment a b (fun i => f i+g i)=segment a b f+segment a b g := by
  simp only [segment,Finset.sum_add_distrib]

/-- All four high-bit choices occur in the non-half-length case; in the
half-length case the displayed total condition is the only extra input. -/
theorem actual_lift {m a b x : Nat} (ha₀ : 0<a) (ha : a<m) (hx₀ : 0<x) (hx : x<2*m)
    (hy₀ : (x+2*a)%(2*m)≠0) (hs : EvenSeamChoice.Seam m (m-a) x b)
    (r₀ ra c₀ cb : Bool)
    (compat : ∀ t, 0<t → t<2*m-1 → shifted m a b x t=0 → 2*(m-a)=m →
      (bitVal cb+bitVal (!c₀)-segment 0 t (carryBit m a b x))+
      (bitVal (!r₀)+bitVal ra-segment t (2*m-1) (carryBit m a b x))=
        segment 0 t (baseline m (m-a))+segment t (2*m-1) (baseline m (m-a))) :
    Rainbow (2*m) (encode (2*m) 0 r₀) (encode (2*m) x ra)
      (encode (2*m) 0 c₀) (encode (2*m) ((x+2*a)%(2*m)) cb) := by
  let h := 2*m
  let n := m-a
  let V := shifted m a b x
  let P := label m a b x
  let K := carryBit m a b x
  have hpos : 0<h := by dsimp [h]; omega
  have hV (i : Nat) (_ : i<h) : V i<h := Nat.mod_lt _ hpos
  have vi (i : Nat) : SameParityPath.vertex m a b i<h := SameParityPath.vertex_lt (by omega) ha
  have hVinj {i j} (hi : i<h) (hj : j<h) (he : V i=V j) : i=j := by
    change (SameParityPath.vertex m a b i+x)%h=(SameParityPath.vertex m a b j+x)%h at he
    have hm : Nat.ModEq h (SameParityPath.vertex m a b i) (SameParityPath.vertex m a b j) :=
      Nat.ModEq.add_right_cancel' x he
    change (SameParityPath.vertex m a b i)%h=(SameParityPath.vertex m a b j)%h at hm
    rw [Nat.mod_eq_of_lt (vi i),Nat.mod_eq_of_lt (vi j)] at hm
    exact congrArg Fin.val ((SameParityPath.path_bijective (b:=b) ha₀ ha).1
      (show SameParityPath.path m a b ha ⟨i,hi⟩=SameParityPath.path m a b ha ⟨j,hj⟩ from Fin.ext hm))
  have hVonto (u : Nat) (hu : u<h) : ∃ i, i<h ∧ V i=u := by
    let f : Fin h → Fin h := fun i => ⟨V i.val,hV _ i.isLt⟩
    have hf : Function.Injective f := fun i j e => Fin.ext (hVinj i.isLt j.isLt (congrArg Fin.val e))
    obtain ⟨i,hi⟩ := Finite.surjective_of_injective hf ⟨u,hu⟩
    exact ⟨i.val,i.isLt,congrArg Fin.val hi⟩
  have hVlast : V (h-1)=x := by
    change (SameParityPath.vertex m a b (2*m-1)+x)%h=x
    rw [(SameParityPath.endpoints (b:=b) ha₀ ha).2,zero_add,Nat.mod_eq_of_lt hx]
  have hV0 : V 0=(x+2*a)%h := by
    change (SameParityPath.vertex m a b 0+x)%h=(x+2*a)%h
    rw [(SameParityPath.endpoints (b:=b) ha₀ ha).1,add_comm]
  obtain ⟨t,ht,hVt⟩ := hVonto 0 hpos
  have ht₀ : 0<t := by
    by_contra hn
    have H : t=0 := by omega
    rw [H,hV0] at hVt
    exact hy₀ hVt
  have ht₁ : t<h-1 := by
    by_contra hn
    have H : t=h-1 := by omega
    rw [H,hVlast] at hVt
    omega
  let L := bitVal cb+bitVal (!c₀)-segment 0 t K
  let R := bitVal (!r₀)+bitVal ra-segment t (h-1) K
  have good : 2*n≠m ∨ L+R=segment 0 t (baseline m n)+segment t (h-1) (baseline m n) := by
    by_cases H : 2*n=m
    · exact Or.inr (compat t ht₀ ht₁ hVt H)
    · exact Or.inl H
  obtain ⟨z,hz,hL,hR⟩ := choose_bits (m:=m) (n:=n) (c:=t) (by dsimp [n]; omega)
    (by dsimp [n]; omega) ht₀ ht₁ L R good
  have hsep (i j : Nat) (hi : i<h-1) (hj : j<h-1) (hn : i≠j) (he : P i=P j) : z i+z j=1 := by
    have H (k : Nat) (hk : k≠2*n-1) : P k%2=1 := by
      change label m a b x k%2=1
      rw [label,if_neg hk]
      omega
    have HS : P (2*n-1)=0 := by simp [P,label,n]
    have hni : i≠2*n-1 := by
      intro ee
      subst i
      have hjn := H j (Ne.symm hn)
      rw [HS] at he
      omega
    have hnj : j≠2*n-1 := by
      intro ee
      subst j
      have hin := H i hn
      rw [HS] at he
      omega
    have he' : Nat.ModEq m (coordinate m n i) (coordinate m n j) := by
      change label m a b x i=label m a b x j at he
      unfold label at he
      rw [if_neg hni,if_neg hnj] at he
      apply Nat.ModEq.add_right_cancel' (b+x+m-a)
      change (coordinate m n i+(b+x+m-a))%m=(coordinate m n j+(b+x+m-a))%m
      change 2*((coordinate m n i+(b+x+m-a))%m)+1=2*((coordinate m n j+(b+x+m-a))%m)+1 at he
      exact Nat.eq_of_mul_eq_mul_left (by decide : 0<2) (Nat.succ.inj he)
    exact hz.2 _ _ ⟨⟨hi,hni⟩,⟨hj,hnj⟩,hn,he'⟩
  have Hl : segment 0 t (fun i => z i+K i)=bitVal cb+bitVal (!c₀) := by
    rw [segment_plus,hL]
    exact sub_add_cancel _ _
  have Hr : segment t (h-1) (fun i => z i+K i)=bitVal (!r₀)+bitVal ra := by
    rw [segment_plus,hR]
    exact sub_add_cancel _ _
  have Rbw := ZeroSeamLift.lift (h:=h) (t:=t) (s:=2*n-1) (by dsimp [h]; omega) ht₀ ht₁
    (by dsimp [h,n]; omega) V hV hVinj hVonto hVt P
    (fun _ hJ => label_correct ha₀ ha hs hJ) (by simp [P,label,n]) (by
      intro j _ hj; change label m a b x j%2=1
      rw [label,if_neg hj]; omega) z hz.1 hsep r₀ ra c₀ cb Hl Hr
  rwa [hVlast,hV0] at Rbw

/-- Complete even, same-parity, different-projected-endpoint construction
for the open-root two-block path. -/
theorem nonhalf {m a b x : Nat} (ha₀ : 0<a) (ha : a<m) (hx₀ : 0<x) (hx : x<2*m)
    (hy₀ : (x+2*a)%(2*m)≠0) (hs : EvenSeamChoice.Seam m (m-a) x b)
    (hn : 2*(m-a)≠m) (r₀ ra c₀ cb : Bool) :
    Rainbow (2*m) (encode (2*m) 0 r₀) (encode (2*m) x ra)
      (encode (2*m) 0 c₀) (encode (2*m) ((x+2*a)%(2*m)) cb) :=
  actual_lift ha₀ ha hx₀ hx hy₀ hs r₀ ra c₀ cb (fun _ _ _ _ h => (hn h).elim)

#print axioms label_correct
#print axioms actual_lift
#print axioms nonhalf

end DensePrime.EvenTwoBlockLift
