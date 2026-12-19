import DensePrimePathPhases

/-! Assemble the actual lifted matching from high bits on an even-base
Hamilton path with exactly one even seam of colour 0. The seam uses the
actual colour 0; no diagonal edge uses it because the diagonal omits the
vertex 0. All other path colours are odd. -/
namespace DensePrime.ZeroSeamLift

open DensePrime.BinaryCarry DensePrime.LiftRealization DensePrime.PathPhases
open DensePrime.PathBitBalance DensePrime.PathSlots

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
    (encode h u b+encode h u b)%(2*h)=2*u := by
  have hlt : 2*u<2*h := by omega
  cases b
  · change (u+u)%(2*h)=2*u
    rw [show u+u=2*u by omega,Nat.mod_eq_of_lt hlt]
  · change (u+h+(u+h))%(2*h)=2*u
    rw [show u+h+(u+h)=2*u+2*h by omega,Nat.add_mod,Nat.mod_self,
      Nat.add_zero,Nat.mod_mod,Nat.mod_eq_of_lt hlt]

/-- If the two segment demands have been met by phase increments, matching
leaves exactly the requested four actual holes. The two endpoint low
labels need not have any specified parity. -/
theorem lift {h t s : Nat} (heven : h%2=0) (ht₀ : 0<t) (ht₁ : t<h-1)
    (hs : s<h-1) (V : Nat → Nat) (hV : ∀ i, i<h → V i<h)
    (hVinj : ∀ {i j}, i<h → j<h → V i=V j → i=j)
    (hVonto : ∀ u, u<h → ∃ i, i<h ∧ V i=u) (hVt : V t=0)
    (P : Nat → Nat) (hP : ∀ i, i<h-1 → (V i+V (i+1))%h=P i)
    (hPs : P s=0) (hPo : ∀ i, i<h-1 → i≠s → P i%2=1)
    (z : Nat → ZMod 2) (hzs : z s=0)
    (hzsep : ∀ i j, i<h-1 → j<h-1 → i≠j → P i=P j → z i+z j=1)
    (r₀ ra c₀ cb : Bool)
    (hL : segment 0 t (fun j => z j+bitVal (carry h (V j) (V (j+1))))=bitVal cb+bitVal (!c₀))
    (hR : segment t (h-1) (fun j => z j+bitVal (carry h (V j) (V (j+1))))=bitVal (!r₀)+bitVal ra) :
    Rainbow h (encode h 0 r₀) (encode h (V (h-1)) ra)
      (encode h 0 c₀) (encode h (V 0) cb) := by
  let K : Nat → ZMod 2 := fun i => bitVal (carry h (V i) (V (i+1)))
  obtain ⟨p,hp₀,hp₁,hphase⟩ :=
    phases_for_segments ht₀ ht₁ (fun j => z j+K j) r₀ ra c₀ cb hL hR
  let r : Edge h t → Nat := encoded V false (!r₀) p
  let c : Edge h t → Nat := encoded V true (!c₀) p
  have hrow (x : Nat) :
      (x<2*h ∧ x≠encode h 0 r₀ ∧ x≠encode h (V (h-1)) ra) ↔ ∃ i, r i=x := by
    have hh := encoded_range ht₀ ht₁ V false (!r₀) p hV hVinj hVonto x
    change (x<2*h ∧ x≠encode h (V t) (!(!r₀)) ∧
      x≠encode h (V (h-1)) (p (h-1))) ↔ ∃ i, r i=x at hh
    simpa only [hVt,Bool.not_not,hp₁] using hh
  have hcol (x : Nat) :
      (x<2*h ∧ x≠encode h 0 c₀ ∧ x≠encode h (V 0) cb) ↔ ∃ i, c i=x := by
    have hh := encoded_range ht₀ ht₁ V true (!c₀) p hV hVinj hVonto x
    change (x<2*h ∧ x≠encode h (V t) (!(!c₀)) ∧
      x≠encode h (V 0) (p 0)) ↔ ∃ i, c i=x at hh
    simpa only [hVt,Bool.not_not,hp₀] using hh
  have hDiag (i : Diag h t) : (r (.inl i)+c (.inl i))%(2*h)=2*V i.val :=
    diagonal_colour (hV _ i.property.1) (!p i.val)
  have hStep (i : Step h) : (r (.inr i)+c (.inr i))%(2*h)=encode h (P i.val) (toBit (z i.val)) := by
    let L := bit false (!r₀) p (Sum.inr i : Edge h t)
    let R := bit true (!c₀) p (Sum.inr i : Edge h t)
    have hi : i.val<h-1 := by have := i.property; omega
    have h₀ := hphase i.val hi
    change bitVal L+bitVal R=z i.val+K i.val at h₀
    have htri : bitVal L+bitVal R+bitVal (toBit (z i.val))=bitVal (carry h (V i.val) (V (i.val+1))) := by
      rw [val_toBit,h₀]
      change (z i.val+K i.val)+z i.val=K i.val
      rw [add_comm (z i.val) (K i.val),add_assoc,double_zero,add_zero]
    have hn : toBit (z i.val)=high h (V i.val) (V (i.val+1)) L R :=
      triangle_bit _ _ _ _ htri
    change (encode h (V i.val) L+encode h (V (i.val+1)) R)%(2*h)=_
    rw [encode_add_mod (hV _ (by omega)) (hV _ (by omega)),←hn,
      base_mod (hV _ (by omega)) (hV _ (by omega)),hP _ hi]
  have hEven (i : Diag h t) : ((r (.inl i)+c (.inl i))%(2*h))%2=0 := by rw [hDiag]; omega
  have hOdd (i : Step h) (hi : i.val≠s) : ((r (.inr i)+c (.inr i))%(2*h))%2=1 := by
    rw [hStep]
    have hp := hPo _ (by have := i.property; omega) hi
    cases toBit (z i.val)
    · simpa [encode] using hp
    · simp [encode] <;> omega
  have hNoDiag (i : Diag h t) : (r (.inl i)+c (.inl i))%(2*h)≠0 := by
    rw [hDiag]
    intro hh
    have ei : V i.val=0 := by omega
    exact i.property.2 (hVinj i.property.1 (by omega) (ei.trans hVt.symm))
  have hSeam (i : Step h) (hi : i.val=s) : (r (.inr i)+c (.inr i))%(2*h)=0 := by
    rw [hStep,hi,hPs,hzs]
    have H : toBit (0:ZMod 2)=false := by decide
    simp [encode,H]
  have no_dc (i : Diag h t) (j : Step h) : (r (.inl i)+c (.inl i))%(2*h)≠(r (.inr j)+c (.inr j))%(2*h) := by
    intro e
    by_cases hj : j.val=s
    · exact hNoDiag i (e.trans (hSeam j hj))
    · have h' := congrArg (fun x : Nat => x%2) e
      rw [hEven,hOdd j hj] at h'
      omega
  apply rainbow_of_index r c
    (encoded_injective V false (!r₀) p hV hVinj)
    (encoded_injective V true (!c₀) p hV hVinj) hrow hcol
  intro i j e
  change (r i+c i)%(2*h)=(r j+c j)%(2*h) at e
  cases i with
  | inl u =>
    cases j with
    | inl v =>
      rw [hDiag,hDiag] at e
      exact congrArg Sum.inl (Subtype.ext (hVinj u.property.1 v.property.1 (by omega)))
    | inr v => exact ((no_dc u v) e).elim
  | inr u =>
    cases j with
    | inl v => exact ((no_dc v u) e.symm).elim
    | inr v =>
      rw [hStep,hStep] at e
      have h_pl (k : Step h) : P k.val<h := by
        rw [←hP _ (by have := k.property; omega)]
        exact Nat.mod_lt _ (by omega)
      obtain ⟨hbase,hbit⟩ := encode_inj (h_pl u) (h_pl v) e
      by_cases he : u.val=v.val
      · exact congrArg Sum.inr (Subtype.ext he)
      · have hsep := hzsep _ _ (by have := u.property; omega) (by have := v.property; omega) he hbase
        have hbit' : z u.val=z v.val := by simpa only [val_toBit] using congrArg bitVal hbit
        rw [←hbit',double_zero] at hsep
        exact (zero_ne_one hsep).elim

#print axioms lift

end DensePrime.ZeroSeamLift
