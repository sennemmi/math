import DensePrimePathTerminal
import DensePrimeMixedParityPath

/-! If row holes are antipodal and the nonzero bottom column hole is
odd, one alternating Hamilton path suffices on every even base.
This is the endpoint-cut analogue of the two-segment lift. -/
namespace DensePrime.AntipodalOddDistance

open scoped BigOperators
open DensePrime.BinaryCarry DensePrime.LiftRealization DensePrime.PathPhases
open DensePrime.PathSlots DensePrime.PathBitBalance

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


private theorem single_segment_color_bits {m : Nat} (hm : 0 < m)
    (carry : Nat → ZMod 2) (goal : ZMod 2) :
    ∃ z : Nat → ZMod 2,
      (∀ i, i < m-1 → z i+z (i+m)=1) ∧
      segment 0 (2*m-1) (fun i => z i+carry i)=goal := by
  let f : Nat → ZMod 2 := fun i => if m ≤ i then 1 else 0
  let A := segment 0 (2*m-1) (fun i => f i+carry i)
  let z : Nat → ZMod 2 := fun i => f i+(if i=m-1 then goal+A else 0)
  refine ⟨z,?_,?_⟩
  · intro i hi
    have h₀ : ¬ m ≤ i := by omega
    have h₁ : m ≤ i+m := by omega
    have h₂ : i ≠ m-1 := by omega
    have h₃ : i+m ≠ m-1 := by omega
    simp [z,f,h₀,h₁,h₂,h₃]
  · have hmem : m-1 ∈ Finset.Ico 0 (2*m-1) := by
      simp only [Finset.mem_Ico]
      omega
    have hv : (∑ i ∈ Finset.Ico 0 (2*m-1), if i=m-1 then goal+A else 0)=goal+A := by
      rw [Finset.sum_eq_single (m-1)]
      · simp
      · intro i _ hi
        simp only [if_neg hi]
      · exact fun hn => (hn hmem).elim
    have hA : segment 0 (2*m-1) (fun i => z i+carry i)=A+(goal+A) := by
      calc
        _ = segment 0 (2*m-1) (fun i => f i+carry i) +
            (∑ i ∈ Finset.Ico 0 (2*m-1), if i=m-1 then goal+A else 0) := by
          unfold segment
          simp only [z,add_right_comm (f _) _ (carry _),Finset.sum_add_distrib]
        _ = _ := by rw [hv]
    rw [hA,add_comm goal A,cancel_dup]

/-- The whole one-antipodal-side, odd projected distance branch. -/
theorem antipodal_odd_distance {m b : Nat} (hm : 0 < m)
    (hb : b<m) (c₀ cb : Bool) :
    Rainbow (2*m) (encode (2*m) 0 false) (encode (2*m) 0 true)
      (encode (2*m) 0 c₀) (encode (2*m) (2*b+1) cb) := by
  let h := 2*m
  let V := MixedParityPath.vertex m 0 b
  have hV (i : Nat) : V i<h := MixedParityPath.vertex_lt hm
  have hVinj {i j : Nat} (hi : i<h) (hj : j<h) (he : V i=V j) : i=j :=
    MixedParityPath.vertices_injective hi hj he
  have hVonto (u : Nat) (hu : u<h) : ∃ i, i<h ∧ V i=u := by
    obtain ⟨i,hi⟩ := (MixedParityPath.path_bijective m 0 b).2 ⟨u,hu⟩
    exact ⟨i.val,i.isLt,congrArg Fin.val hi⟩
  have hV0 : V 0=2*b+1 := by
    simpa only [V,Nat.mod_eq_of_lt hb] using (MixedParityPath.endpoints (a:=0) (b:=b) hm).1
  have hVlast : V (h-1)=0 := by
    simpa only [V,h,Nat.zero_mod,Nat.mul_zero] using (MixedParityPath.endpoints (a:=0) (b:=b) hm).2
  let k : Nat → ZMod 2 := fun i => bitVal (carry h (V i) (V (i+1)))
  obtain ⟨z,hsep,hz⟩ := single_segment_color_bits hm k (bitVal cb + bitVal (!c₀))
  let d : Nat → ZMod 2 := fun i => z i+k i
  let p : Nat → Bool := fun j => toBit (bitVal cb+segment 0 j d)
  have hp₀ : p 0=cb := by simp [p,segment_self]
  have hpt : p (h-1)= !c₀ := by simp only [p,h,d,hz,cancel_dup,toBit_val]
  have hphase (j : Nat) : bitVal (p j)+bitVal (p (j+1))=z j+k j := by
    simp only [p,val_toBit,segment_succ (Nat.zero_le j)]
    rw [← add_assoc (bitVal cb) (segment 0 j d) (d j),cancel_dup]
  let r : Edge h (h-1) → Nat := encoded V false (p (h-1)) p
  let c : Edge h (h-1) → Nat := encoded V true (p (h-1)) p
  have hhp : 0<h := by dsimp [h]; omega
  have ht : h-1<h := by omega
  have hrow (x : Nat) :
      (x<2*h ∧ x≠encode h 0 false ∧ x≠encode h 0 true) ↔ ∃ i, r i=x := by
    have hh := encoded_range_boundary hhp ht V false (p (h-1)) p (fun _=>rfl)
      (fun i _=>hV i) hVinj hVonto x
    change (x<2*h ∧ x≠encode h (V (h-1)) (!(p (h-1))) ∧
      x≠encode h (V (h-1)) (p (h-1))) ↔ ∃ i, r i=x at hh
    rw [hVlast,hpt,Bool.not_not] at hh
    cases c₀
    · exact hh
    · exact (show (_ ∧ _ ∧ _) ↔ (_ ∧ _ ∧ _) from
          ⟨fun e => ⟨e.1,e.2.2,e.2.1⟩,fun e => ⟨e.1,e.2.2,e.2.1⟩⟩).trans hh
  have hcol (x : Nat) :
      (x<2*h ∧ x≠encode h 0 c₀ ∧ x≠encode h (2*b+1) cb) ↔ ∃ i, c i=x := by
    have hh := encoded_range_boundary hhp ht V true (p (h-1)) p (fun _=>rfl)
      (fun i _=>hV i) hVinj hVonto x
    change (x<2*h ∧ x≠encode h (V (h-1)) (!(p (h-1))) ∧
      x≠encode h (V 0) (p 0)) ↔ ∃ i, c i=x at hh
    simpa only [hVlast,hpt,Bool.not_not,hV0,hp₀] using hh
  have hDiag (i : Diag h (h-1)) : (r (.inl i)+c (.inl i))%(2*h) = 2*V i.val :=
    diagonal_colour (hV _) (!p i.val)
  have hStep (i : Step h) : (r (.inr i)+c (.inr i))%(2*h) =
      encode h (2*((b+1+i.val)%m)+1) (toBit (z i.val)) := by
    let L := bit false (p (h-1)) p (Sum.inr i : Edge h (h-1))
    let R := bit true (p (h-1)) p (Sum.inr i : Edge h (h-1))
    have hi : i.val<h-1 := by have := i.property; omega
    have he := hphase i.val
    have hL : L = p i.val := by
      unfold L
      change (if i.val + offset false = h-1 then p (h-1) else p (i.val + offset false)) = _
      simp [offset, Nat.ne_of_lt hi]
    have hR : R = p (i.val+1) := by
      unfold R
      change (if i.val+offset true = h-1 then p (h-1) else p (i.val+offset true)) = _
      by_cases hk : i.val+1=h-1 <;> simp [offset,hk]
    rw [← hL,← hR] at he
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
    apply congrArg (fun x => encode h x (toBit (z i.val)))
    simpa only [Nat.zero_add,V,h] using
      (MixedParityPath.edge_colour (a:=0) (b:=b) (j:=i.val) hm)
  have hOdd (j : Step h) : ((r (.inr j)+c (.inr j))%(2*h))%2=1 := by
    rw [hStep]
    cases he : toBit (z j.val) <;> simp [encode,he,h] <;> omega
  have hEven (j : Diag h (h-1)) : ((r (.inl j)+c (.inl j))%(2*h))%2=0 := by
    rw [hDiag]
    omega
  apply rainbow_of_index r c
    (encoded_injective V false (p (h-1)) p (fun i _=>hV i) hVinj)
    (encoded_injective V true (p (h-1)) p (fun i _=>hV i) hVinj) hrow hcol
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
      have h₁ : 2*((b+1+u.val)%m)+1<h := by
        have hh := Nat.mod_lt (b+1+u.val) hm
        dsimp [h]
        omega
      have h₂ : 2*((b+1+v.val)%m)+1<h := by
        have hh := Nat.mod_lt (b+1+v.val) hm
        dsimp [h]
        omega
      obtain ⟨hbase,hbit⟩ := encode_inj h₁ h₂ he
      have hez : z u.val=z v.val := by
        simpa only [val_toBit] using congrArg bitVal hbit
      have hu := u.property
      have hv := v.property
      have hpair := period_pair (m:=m) (k:=b+1) (i:=u.val) (j:=v.val)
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

#print axioms antipodal_odd_distance

end DensePrime.AntipodalOddDistance
