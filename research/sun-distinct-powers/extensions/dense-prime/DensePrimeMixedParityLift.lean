import DensePrimeMixedParityPath
import DensePrimePathPhases

/-! End-to-end lift for the even-base, different-parity branch of the
two-hole problem. Both row holes and both column holes have arbitrary
high bits. No graph search or finite bound is needed. -/

namespace DensePrime.MixedParityLift

open DensePrime.BinaryCarry DensePrime.LiftRealization DensePrime.PathPhases
open DensePrime.PathSlots

private theorem base_mod {h x y : Nat} (hx : x<h) (hy : y<h) :
    base h x y = (x+y)%h := by
  by_cases hb : h≤x+y
  · unfold base
    rw [if_pos hb]
    have hlt : x+y-h<h := by omega
    have hsum : x+y = (x+y-h)+h := by omega
    calc
      x+y-h = ((x+y-h)+h)%h := by
        rw [Nat.add_mod,Nat.mod_self,Nat.add_zero,Nat.mod_mod,Nat.mod_eq_of_lt hlt]
      _ = (x+y)%h := congrArg (fun z => z%h) hsum.symm
  · unfold base
    rw [if_neg hb, Nat.mod_eq_of_lt (by omega : x+y<h)]

private theorem diagonal_colour {h u : Nat} (hu : u<h) (b : Bool) :
    (encode h u b + encode h u b)%(2*h) = 2*u := by
  have hlt : 2*u<2*h := by omega
  cases b
  · change (u+u)%(2*h)=2*u
    rw [show u+u=2*u by omega,Nat.mod_eq_of_lt hlt]
  · change (u+h+(u+h))%(2*h)=2*u
    rw [show u+h+(u+h)=2*u+2*h by omega,Nat.add_mod,Nat.mod_self,
      Nat.add_zero,Nat.mod_mod,Nat.mod_eq_of_lt hlt]

private theorem mod_reduce {m i : Nat} (hi : i<2*m) :
    i%m = if i<m then i else i-m := by
  by_cases h : i<m
  · exact (Nat.mod_eq_of_lt h).trans (if_pos h).symm
  · rw [if_neg h]
    have hlt : i-m<m := by omega
    have he : i=(i-m)+m := by omega
    calc
      i%m = ((i-m)+m)%m := congrArg (fun z => z%m) he
      _ = i-m := by
        rw [Nat.add_mod,Nat.mod_self,Nat.add_zero,Nat.mod_mod,Nat.mod_eq_of_lt hlt]

private theorem period_pair {m k i j : Nat} (hi : i<2*m) (hj : j<2*m)
    (he : (k+i)%m=(k+j)%m) :
    i=j ∨ i+m=j ∨ j+m=i := by
  have h : Nat.ModEq m i j := Nat.ModEq.add_left_cancel' k he
  change i%m=j%m at h
  rw [mod_reduce hi,mod_reduce hj] at h
  split at h <;> split at h <;> omega

/-- Perfect rainbow matching for the normalized even-base case when the
nonzero row bottom hole is even and the nonzero column bottom hole is odd.
Transposition yields the reverse orientation. -/
theorem mixed_parity_rainbow {m a b : Nat} (hm : 2≤m)
    (ha₀ : 0<a) (ha : a<m) (hb : b<m) (r₀ ra c₀ cb : Bool) :
    Rainbow (2*m) (encode (2*m) 0 r₀) (encode (2*m) (2*a) ra)
      (encode (2*m) 0 c₀) (encode (2*m) (2*b+1) cb) := by
  let h := 2*m
  let V := MixedParityPath.vertex m a b
  have hpos : 0<m := by omega
  have hV (i : Nat) : V i<h := MixedParityPath.vertex_lt hpos
  have hVinj {i j : Nat} (hi : i<h) (hj : j<h) (he : V i=V j) : i=j :=
    MixedParityPath.vertices_injective hi hj he
  have hVonto (u : Nat) (hu : u<h) : ∃ i, i<h ∧ V i=u := by
    obtain ⟨i,hi⟩ := (MixedParityPath.path_bijective m a b).2 ⟨u,hu⟩
    exact ⟨i.val,i.isLt,congrArg Fin.val hi⟩
  have hV0 : V 0=2*b+1 := by
    simpa only [V,Nat.mod_eq_of_lt hb] using (MixedParityPath.endpoints (a:=a) (b:=b) hpos).1
  have hVlast : V (h-1)=2*a := by
    simpa only [V,h,Nat.mod_eq_of_lt ha] using (MixedParityPath.endpoints (a:=a) (b:=b) hpos).2
  obtain ⟨t,htop,hVt⟩ := hVonto 0 (by dsimp [h]; omega)
  have ht₀ : 0<t := by
    by_contra hn
    have h₀ : t=0 := by omega
    rw [h₀,hV0] at hVt
    omega
  have ht₁ : t<h-1 := by
    by_contra hn
    have hl : t=h-1 := by omega
    rw [hl,hVlast] at hVt
    omega
  let k : Nat → ZMod 2 := fun i => bitVal (carry h (V i) (V (i+1)))
  obtain ⟨z,hsep,hL,hR⟩ := DensePrime.PathBitBalance.two_segment_color_bits hm
      ht₀ ht₁ k (bitVal cb + bitVal (!c₀)) (bitVal (!r₀)+bitVal ra)
  obtain ⟨p,hp₀,hp₁,hphase⟩ :=
    phases_for_segments ht₀ ht₁ (fun j=>z j+k j) r₀ ra c₀ cb hL hR
  let r : Edge h t → Nat := encoded V false (!r₀) p
  let c : Edge h t → Nat := encoded V true (!c₀) p
  have hrow (x : Nat) :
      (x<2*h ∧ x≠encode h 0 r₀ ∧ x≠encode h (2*a) ra) ↔ ∃ i, r i=x := by
    have hh := encoded_range ht₀ ht₁ V false (!r₀) p (fun i _=>hV i) hVinj hVonto x
    change (x<2*h ∧ x≠encode h (V t) (!(!r₀)) ∧
      x≠encode h (V (h-1)) (p (h-1))) ↔ ∃ i, r i=x at hh
    simpa only [hVt,Bool.not_not,hVlast,hp₁] using hh
  have hcol (x : Nat) :
      (x<2*h ∧ x≠encode h 0 c₀ ∧ x≠encode h (2*b+1) cb) ↔ ∃ i, c i=x := by
    have hh := encoded_range ht₀ ht₁ V true (!c₀) p (fun i _=>hV i) hVinj hVonto x
    change (x<2*h ∧ x≠encode h (V t) (!(!c₀)) ∧ x≠encode h (V 0) (p 0)) ↔
      ∃ i, c i=x at hh
    simpa only [hVt,Bool.not_not,hV0,hp₀] using hh
  have hDiag (i : Diag h t) : (r (.inl i)+c (.inl i))%(2*h) = 2*V i.val :=
    diagonal_colour (hV _) (!p i.val)
  have hStep (i : Step h) : (r (.inr i)+c (.inr i))%(2*h) =
      encode h (2*((a+b+1+i.val)%m)+1) (toBit (z i.val)) := by
    let L := bit false (!r₀) p (Sum.inr i : Edge h t)
    let R := bit true (!c₀) p (Sum.inr i : Edge h t)
    have hi : i.val<h-1 := by have := i.property; omega
    have he := hphase i.val hi
    change bitVal L+bitVal R = z i.val + k i.val at he
    have htri : bitVal L+bitVal R+bitVal (toBit (z i.val)) =
        bitVal (carry h (V i.val) (V (i.val+1))) := by
      rw [val_toBit,he]
      change (z i.val+k i.val)+z i.val = k i.val
      rw [add_comm (z i.val) (k i.val),add_assoc,double_zero,add_zero]
    have hh : toBit (z i.val) = high h (V i.val) (V (i.val+1)) L R :=
      triangle_bit _ _ _ _ htri
    change (encode h (V i.val) L + encode h (V (i.val+1)) R)%(2*h) = _
    rw [encode_add_mod (hV _) (hV _), ← hh, base_mod (hV _) (hV _)]
    exact congrArg (fun x => encode h x (toBit (z i.val)))
      (MixedParityPath.edge_colour (a:=a) (b:=b) (j:=i.val) hpos)
  have hOdd (j : Step h) : ((r (.inr j)+c (.inr j))%(2*h))%2=1 := by
    rw [hStep]
    cases he : toBit (z j.val) <;> simp [encode,he,h] <;> omega
  have hEven (j : Diag h t) : ((r (.inl j)+c (.inl j))%(2*h))%2=0 := by
    rw [hDiag]
    omega
  apply rainbow_of_index r c
    (encoded_injective V false (!r₀) p (fun i _=>hV i) hVinj)
    (encoded_injective V true (!c₀) p (fun i _=>hV i) hVinj) hrow hcol
  intro i j he
  change (r i+c i)%(2*h)=(r j+c j)%(2*h) at he
  cases i with
  | inl u =>
    cases j with
    | inl v =>
      rw [hDiag,hDiag] at he
      exact congrArg Sum.inl (Subtype.ext
        (hVinj u.property.1 v.property.1 (by omega)))
    | inr v =>
      have hh := congrArg (fun n : Nat => n%2) he
      rw [hEven,hOdd] at hh
      omega
  | inr u =>
    cases j with
    | inl v =>
      have hh := congrArg (fun n : Nat => n%2) he
      rw [hOdd,hEven] at hh
      omega
    | inr v =>
      rw [hStep,hStep] at he
      have h₁ : 2*((a+b+1+u.val)%m)+1<h := by
        have hh := Nat.mod_lt (a+b+1+u.val) hpos
        dsimp [h]
        omega
      have h₂ : 2*((a+b+1+v.val)%m)+1<h := by
        have hh := Nat.mod_lt (a+b+1+v.val) hpos
        dsimp [h]
        omega
      obtain ⟨hbase,hbit⟩ := encode_inj h₁ h₂ he
      have hez : z u.val=z v.val := by
        simpa only [val_toBit] using congrArg bitVal hbit
      have hu := u.property
      have hv := v.property
      have hpair := period_pair (m:=m) (k:=a+b+1) (i:=u.val) (j:=v.val)
        (by dsimp [h] at hu; omega) (by dsimp [h] at hv; omega) (by omega)
      rcases hpair with hh | hh | hh
      · exact congrArg Sum.inr (Subtype.ext hh)
      · have hlow : u.val<m-1 := by dsimp [h] at hv; omega
        have hcontra := hsep u.val hlow
        rw [hh,← hez,double_zero] at hcontra
        exact (zero_ne_one hcontra).elim
      · have hlow : v.val<m-1 := by dsimp [h] at hu; omega
        have hcontra := hsep v.val hlow
        rw [hh,hez,double_zero] at hcontra
        exact (zero_ne_one hcontra).elim

#print axioms mixed_parity_rainbow

end DensePrime.MixedParityLift
