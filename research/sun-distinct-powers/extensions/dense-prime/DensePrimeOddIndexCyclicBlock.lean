import DensePrimeOddIndexUnion
import DensePrimeCyclicOneHole

/-! An arbitrary translate of the even cyclic one-hole skeleton inside
a fibre of a quotient. Its missing colour is the sum of the missing row,
the missing column, and the antipode of the kernel. -/
namespace DensePrime.OddIndexCyclicBlock

open DensePrime.OddIndexUnion DensePrime.CyclicOneHole

variable {G Q : Type*} [AddCommGroup G] [AddCommGroup Q]

/-- The kernel embedding is supplied as an additive homomorphism, together
with its exact range. It need not be a direct factor of the group. -/
theorem fibre_one_hole {h : Nat} (hh : 0<h) (π : G →+ Q)
    (e : ZMod (2*h) →+ G) (he : Function.Injective e)
    (hrange : ∀ x : G, π x=0 ↔ ∃ w : ZMod (2*h), e w=x)
    (j : Q) (a b : G) (ha : π a=j) (hb : π b=j) :
    ∃ E : G → G → Prop,
      RainbowGraph (fun x => π x=j ∧ x≠a) (fun y => π y=j ∧ y≠b) E ∧
      ¬ColourUsed E (a+b+e (h:ZMod (2*h))) := by
  letI : NeZero (2*h) := ⟨by omega⟩
  let d : ZMod (2*h) := ((2*h-1:Nat):ZMod (2*h))
  let t : ZMod (2*h) := (h:ZMod (2*h))
  let u : Fin (2*h-1) → ZMod (2*h) := fun i => (i.val:ZMod (2*h))
  let v : Fin (2*h-1) → ZMod (2*h) := fun i => (assign h i.val:ZMod (2*h))
  have dvd (i : Fin (2*h-1)) : assign h i.val<2*h ∧ assign h i.val≠h :=
    let H := (col_range (h:=h) (x:=assign h i.val)).mpr ⟨i,rfl⟩
    ⟨H.1,H.2.1⟩
  have vr (i : Fin (2*h-1)) : (v i).val=assign h i.val := ZMod.val_natCast_of_lt (dvd i).1
  have ur (i : Fin (2*h-1)) : (u i).val=i.val := ZMod.val_natCast_of_lt (by have := i.isLt; omega)
  have dr : d.val=2*h-1 := ZMod.val_natCast_of_lt (by omega)
  have tr : t.val=h := ZMod.val_natCast_of_lt (by omega)
  have hn (i : Fin (2*h-1)) : u i≠d := by
    intro h'
    have := i.isLt
    have E := congrArg ZMod.val h'
    rw [ur,dr] at E
    omega
  have hm (i : Fin (2*h-1)) : v i≠t := by
    intro h'
    have E := congrArg ZMod.val h'
    rw [vr,tr] at E
    exact (dvd i).2 E
  have uh : Function.Injective u := by
    intro i k h'
    apply Fin.ext
    have E := congrArg ZMod.val h'
    rwa [ur,ur] at E
  have vh : Function.Injective v := by
    intro i k h'
    apply Fin.ext
    have E := congrArg ZMod.val h'
    rw [vr,vr] at E
    have hi := i.isLt
    have hk := k.isLt
    unfold assign at E
    split_ifs at E <;> omega
  have us {x : ZMod (2*h)} (hx : x≠d) : ∃ i, u i=x := by
    have hv₁ : x.val<2*h := ZMod.val_lt x
    have hv₂ : x.val≠2*h-1 := by
      intro E
      apply hx
      exact (ZMod.natCast_zmod_val x).symm.trans (congrArg (fun n : Nat => (n:ZMod (2*h))) E)
    exact ⟨⟨x.val,by omega⟩,ZMod.natCast_zmod_val x⟩
  have vs {x : ZMod (2*h)} (hx : x≠t) : ∃ i, v i=x := by
    have hv₁ : x.val<2*h := ZMod.val_lt x
    have hv₂ : x.val≠h := by
      intro E
      apply hx
      exact (ZMod.natCast_zmod_val x).symm.trans (congrArg (fun n : Nat => (n:ZMod (2*h))) E)
    obtain ⟨i,hi⟩ := (col_range (h:=h) (x:=x.val)).mp ⟨hv₁,hv₂,hv₂⟩
    exact ⟨i,(congrArg (fun n : Nat => (n:ZMod (2*h))) hi).trans (ZMod.natCast_zmod_val x)⟩
  have colour_nat (i : Fin (2*h-1)) : (u i+v i).val=(i.val+assign h i.val)%(2*h) := by
    simpa only [u,v, Nat.cast_add] using ZMod.val_natCast (2*h) (i.val+assign h i.val)
  have zn (i : Fin (2*h-1)) : u i+v i≠d := by
    intro H
    have H' := congrArg ZMod.val H
    rw [colour_nat,dr] at H'
    have K := (exact_missing_colour (x:=2*h-1) hh).mpr ⟨i,H'⟩
    omega
  have injz : Function.Injective (fun i => u i+v i) := by
    intro i k H
    apply Fin.ext
    have ev := congrArg ZMod.val H
    change (u i+v i).val=(u k+v k).val at ev
    rw [colour_nat,colour_nat] at ev
    have hi := i.isLt
    have hk := k.isLt
    have clr (l : Fin (2*h-1)) :
        (l.val+assign h l.val)%(2*h)=(if l.val<h then 2*l.val else 2*l.val+1-2*h) := by
      have hl := l.isLt
      unfold assign
      split_ifs with hlt
      · rw [show l.val+l.val=2*l.val by omega,Nat.mod_eq_of_lt (by omega : 2*l.val<2*h)]
      · rw [show l.val+(l.val+1)=(2*l.val+1-2*h)+2*h by omega,
          Nat.add_mod,Nat.mod_self,Nat.add_zero,Nat.mod_mod,
          Nat.mod_eq_of_lt (by omega : 2*l.val+1-2*h<2*h)]
    rw [clr,clr] at ev
    split_ifs at ev <;> omega
  have zeroE (w : ZMod (2*h)) : π (e w)=0 := (hrange _).mpr ⟨w,rfl⟩
  let r : Fin (2*h-1) → G := fun k => a+e (u k-d)
  let c : Fin (2*h-1) → G := fun k => b+e (v k-t)
  have rp (k : Fin (2*h-1)) : π (r k)=j := by dsimp only [r]; rw [map_add,zeroE,ha,add_zero]
  have cp (k : Fin (2*h-1)) : π (c k)=j := by dsimp only [c]; rw [map_add,zeroE,hb,add_zero]
  have ra (k : Fin (2*h-1)) : r k≠a := by
    intro H
    have H' : e (u k-d)=0 := by dsimp [r] at H; exact add_left_cancel (H.trans (add_zero a).symm)
    exact hn k (sub_eq_zero.mp (he (H'.trans e.map_zero.symm)))
  have cb (k : Fin (2*h-1)) : c k≠b := by
    intro H
    have H' : e (v k-t)=0 := by dsimp [c] at H; exact add_left_cancel (H.trans (add_zero b).symm)
    exact hm k (sub_eq_zero.mp (he (H'.trans e.map_zero.symm)))
  have ri : Function.Injective r := by
    intro i k H
    apply uh
    exact sub_left_inj.mp (he (add_left_cancel H))
  have ci : Function.Injective c := by
    intro i k H
    apply vh
    exact sub_left_inj.mp (he (add_left_cancel H))
  have rs (x : G) (hx : π x=j) (hxa : x≠a) : ∃ k, r k=x := by
    obtain ⟨w,hw⟩ := (hrange (x-a)).mp (by rw [map_sub,hx,ha,sub_self])
    have hw₀ : w+d≠d := by
      intro H
      have H' : w=0 := add_right_cancel (H.trans (zero_add d).symm)
      rw [H',map_zero] at hw
      exact hxa (sub_eq_zero.mp hw.symm)
    obtain ⟨k,hk⟩ := us hw₀
    refine ⟨k,?_⟩
    dsimp only [r]
    rw [hk,add_sub_cancel_right,hw]
    abel
  have cs (y : G) (hy : π y=j) (hyb : y≠b) : ∃ k, c k=y := by
    obtain ⟨w,hw⟩ := (hrange (y-b)).mp (by rw [map_sub,hy,hb,sub_self])
    have hw₀ : w+t≠t := by
      intro H
      have H' : w=0 := add_right_cancel (H.trans (zero_add t).symm)
      rw [H',map_zero] at hw
      exact hyb (sub_eq_zero.mp hw.symm)
    obtain ⟨k,hk⟩ := vs hw₀
    refine ⟨k,?_⟩
    dsimp only [c]
    rw [hk,add_sub_cancel_right,hw]
    abel
  have rz (k : Fin (2*h-1)) : r k+c k=a+b+e (u k+v k-d-t) := by
    dsimp [r,c]
    rw [show u k+v k-d-t=(u k-d)+(v k-t) by abel,map_add]
    abel
  have tt : t+t=0 := by
    have H := ZMod.natCast_self (2*h)
    change ((h:ZMod (2*h)))+h=0
    simpa only [Nat.cast_mul, Nat.cast_ofNat,two_mul,Nat.cast_add] using H
  let E : G → G → Prop := fun x y => ∃ k, r k=x ∧ c k=y
  refine ⟨E,?_,?_⟩
  · constructor
    · rintro _ _ ⟨k,rfl,rfl⟩
      exact ⟨⟨rp k,ra k⟩,⟨cp k,cb k⟩⟩
    · intro x hx
      obtain ⟨k,hk⟩ := rs x hx.1 hx.2
      refine ⟨c k,⟨k,hk,rfl⟩,?_⟩
      rintro y ⟨l,hl,rfl⟩
      rw [ri (hl.trans hk.symm)]
    · intro y hy
      obtain ⟨k,hk⟩ := cs y hy.1 hy.2
      refine ⟨r k,⟨k,rfl,hk⟩,?_⟩
      rintro x ⟨l,rfl,hl⟩
      rw [ci (hl.trans hk.symm)]
    · rintro _ _ _ _ ⟨i,rfl,rfl⟩ ⟨k,rfl,rfl⟩ H
      rw [rz,rz] at H
      have H' := he (add_left_cancel H)
      have H'' : u i+v i=u k+v k := sub_left_inj.mp (sub_left_inj.mp H')
      rw [injz H'']
      exact ⟨rfl,rfl⟩
  · rintro ⟨_,_,⟨k,rfl,rfl⟩,H⟩
    change r k+c k=a+b+e t at H
    rw [rz] at H
    have HE := he (add_left_cancel H)
    apply zn k
    calc
      u k+v k = (u k+v k-d-t)+t+d := by abel
      _ = t+t+d := by rw [HE]
      _ = d := by rw [tt,zero_add]

#print axioms fibre_one_hole

end DensePrime.OddIndexCyclicBlock
