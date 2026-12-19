import DensePrimePathTerminal
import DensePrimeEvenTwoBlockLift

/-! Terminal analogue of the zero-seam lift: both row holes lie above
vertex 0. When a free odd singleton is present, it pays the only path
phase equation. This covers the open even-gap one-antipodal branch. -/
namespace DensePrime.AntipodalZeroSeam

open DensePrime.BinaryCarry DensePrime.LiftRealization DensePrime.PathPhases
open DensePrime.PathSlots DensePrime.PathBitBalance
open DensePrime.EvenSameColourPairs DensePrime.EvenPairSlots
open scoped BigOperators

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

/-- Realize one antipodal row pair from any projected zero-seam path
with its single phase sum fixed. -/
theorem lift {h s : Nat} (hpos : 0<h) (heven : h%2=0) (hs : s<h-1)
    (V : Nat → Nat) (Vlt : ∀ i, V i<h)
    (hVinj : ∀ {i j}, i<h → j<h → V i=V j → i=j)
    (hVonto : ∀ u, u<h → ∃ i, i<h ∧ V i=u) (hVlast : V (h-1)=0)
    (P : Nat → Nat) (hP : ∀ i, i<h-1 → (V i+V (i+1))%h=P i)
    (hPs : P s=0) (hPo : ∀ i, i<h-1 → i≠s → P i%2=1)
    (z : Nat → ZMod 2) (hzs : z s=0)
    (hzsep : ∀ i j, i<h-1 → j<h-1 → i≠j → P i=P j → z i+z j=1)
    (c₀ cb : Bool)
    (hz : segment 0 (h-1) (fun j => z j+bitVal (carry h (V j) (V (j+1))))=bitVal cb+bitVal (!c₀)) :
    Rainbow h (encode h 0 false) (encode h 0 true) (encode h 0 c₀) (encode h (V 0) cb) := by
  let k : Nat → ZMod 2 := fun i => bitVal (carry h (V i) (V (i+1)))
  have hV : ∀ i, V i<h := Vlt
  let d : Nat → ZMod 2 := fun i => z i+k i
  let p : Nat → Bool := fun j => toBit (bitVal cb+segment 0 j d)
  have hp₀ : p 0=cb := by simp [p,segment_self]
  have hzD : segment 0 (h-1) d=bitVal cb+bitVal (!c₀) := hz
  have hpt : p (h-1)= !c₀ := by simp only [p,hzD,cancel_dup,toBit_val]
  have hphase (j : Nat) : bitVal (p j)+bitVal (p (j+1))=z j+k j := by
    simp only [p,val_toBit,segment_succ (Nat.zero_le j)]
    rw [← add_assoc (bitVal cb) (segment 0 j d) (d j),cancel_dup]
  let r : Edge h (h-1) → Nat := encoded V false (p (h-1)) p
  let c : Edge h (h-1) → Nat := encoded V true (p (h-1)) p
  have hhp : 0<h := hpos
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
      (x<2*h ∧ x≠encode h 0 c₀ ∧ x≠encode h (V 0) cb) ↔ ∃ i, c i=x := by
    have hh := encoded_range_boundary hhp ht V true (p (h-1)) p (fun _=>rfl)
      (fun i _=>hV i) hVinj hVonto x
    change (x<2*h ∧ x≠encode h (V (h-1)) (!(p (h-1))) ∧
      x≠encode h (V 0) (p 0)) ↔ ∃ i, c i=x at hh
    simpa only [hVlast,hpt,Bool.not_not,hp₀] using hh
  have hDiag (i : Diag h (h-1)) : (r (.inl i)+c (.inl i))%(2*h) = 2*V i.val :=
    diagonal_colour (hV _) (!p i.val)
  have hStep (i : Step h) : (r (.inr i)+c (.inr i))%(2*h) =
      encode h (P i.val) (toBit (z i.val)) := by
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
    exact congrArg (fun x => encode h x (toBit (z i.val))) (hP _ hi)
  have hEven (i : Diag h (h-1)) : ((r (.inl i)+c (.inl i))%(2*h))%2=0 := by rw [hDiag]; omega
  have hOdd (i : Step h) (hi : i.val≠s) : ((r (.inr i)+c (.inr i))%(2*h))%2=1 := by
    rw [hStep]
    have hp := hPo _ (by have := i.property; omega) hi
    cases hb : toBit (z i.val) <;> simp [encode,hp,Nat.add_mod,heven]
  have hNoDiag (i : Diag h (h-1)) : (r (.inl i)+c (.inl i))%(2*h)≠0 := by
    rw [hDiag]
    intro hh
    have ei : V i.val=0 := by omega
    exact i.property.2 (hVinj i.property.1 (by omega) (ei.trans hVlast.symm))
  have hSeam (i : Step h) (hi : i.val=s) : (r (.inr i)+c (.inr i))%(2*h)=0 := by
    rw [hStep,hi,hPs,hzs]
    have H : toBit (0:ZMod 2)=false := by decide
    simp [encode,H]
  have no_dc (i : Diag h (h-1)) (j : Step h) : (r (.inl i)+c (.inl i))%(2*h)≠(r (.inr j)+c (.inr j))%(2*h) := by
    intro e
    by_cases hj : j.val=s
    · exact hNoDiag i (e.trans (hSeam j hj))
    · have h' := congrArg (fun x : Nat => x%2) e
      rw [hEven,hOdd j hj] at h'
      omega
  apply rainbow_of_index r c
    (encoded_injective V false (p (h-1)) p (fun i _ => hV i) hVinj)
    (encoded_injective V true (p (h-1)) p (fun i _ => hV i) hVinj) hrow hcol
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
        exact Nat.mod_lt _ hpos
      obtain ⟨hbase,hbit⟩ := encode_inj (h_pl u) (h_pl v) e
      by_cases he : u.val=v.val
      · exact congrArg Sum.inr (Subtype.ext he)
      · have hsep := hzsep _ _ (by have := u.property; omega) (by have := v.property; omega) he hbase
        have hbit' : z u.val=z v.val := by simpa only [val_toBit] using congrArg bitVal hbit
        rw [←hbit',double_zero] at hsep
        exact (zero_ne_one hsep).elim

private theorem segment_plus (a b : Nat) (f g : Nat → ZMod 2) :
    segment a b (fun i => f i+g i)=segment a b f+segment a b g := by
  simp only [segment,Finset.sum_add_distrib]

private theorem choose_terminal {m n : Nat} (hn : 0<n) (hN : n<m) (hhalf : 2*n≠m)
    (K : Nat → ZMod 2) (D : ZMod 2) :
    ∃ z : Nat → ZMod 2, EvenPairBalance.Valid (Pair m n) (2*n-1) z ∧
      segment 0 (2*m-1) (fun i => z i+K i)=D := by
  let f := baseline m n
  let t := 2*m-1
  have hf := valid_baseline hn hN
  obtain ⟨j,hj⟩ := has_singleton hn hN hhalf
  let u := D-(segment 0 t f+segment 0 t K)
  let z : Nat → ZMod 2 := fun i => f i+u*atom j i
  refine ⟨z,⟨?_,?_⟩,?_⟩
  · simp only [z,atom,if_neg (Ne.symm hj.1.2),mul_zero,add_zero]
    exact hf.1
  · intro a b hp
    have ha : a≠j := by
      intro H
      subst a
      exact hp.2.2.1 (hj.2 b hp.2.1 hp.2.2.2)
    have hb : b≠j := by
      intro H
      subst b
      exact hp.2.2.1 (hj.2 a hp.1 hp.2.2.2.symm).symm
    simp only [z,atom,if_neg ha,if_neg hb,mul_zero,add_zero]
    exact hf.2 a b hp
  · have him : segment 0 t (atom j)=1 := by simp [segment,atom,t,hj.1.1]
    have hx : segment 0 t (fun i => u*atom j i)=u*segment 0 t (atom j) := by
      simp only [segment,Finset.mul_sum]
    change segment 0 t (fun i => (f i+u*atom j i)+K i)=D
    rw [segment_plus,segment_plus,hx,him,mul_one,add_right_comm]
    dsimp only [u]
    abel

/-- Actual antipodal row solution for the non-half-length even-distance
route. For odd m, its seam always admits a choice and the half-length
exception is impossible. -/
theorem even_distance_nonhalf {m a b : Nat} (ha₀ : 0<a) (ha : a<m) (hn : 2*(m-a)≠m)
    (hs : EvenSeamChoice.Seam m (m-a) 0 b) (c₀ cb : Bool) :
    Rainbow (2*m) (encode (2*m) 0 false) (encode (2*m) 0 true)
      (encode (2*m) 0 c₀) (encode (2*m) (2*a) cb) := by
  let h := 2*m
  let n := m-a
  let V := SameParityPath.vertex m a b
  let P := EvenTwoBlockLift.label m a b 0
  let k : Nat → ZMod 2 := fun i => bitVal (carry h (V i) (V (i+1)))
  have hpos : 0<h := by dsimp [h]; omega
  have hv (i : Nat) : V i<h := SameParityPath.vertex_lt (by omega) ha
  have hi {i j : Nat} (hi₀ : i<h) (hj₀ : j<h) (H : V i=V j) : i=j :=
    congrArg Fin.val ((SameParityPath.path_bijective (b:=b) ha₀ ha).1
      (show SameParityPath.path m a b ha ⟨i,hi₀⟩=SameParityPath.path m a b ha ⟨j,hj₀⟩ from Fin.ext H))
  have ho (u : Nat) (hu : u<h) : ∃ i, i<h ∧ V i=u := by
    obtain ⟨i,e⟩ := (SameParityPath.path_bijective (b:=b) ha₀ ha).2 ⟨u,hu⟩
    exact ⟨i.val,i.isLt,congrArg Fin.val e⟩
  obtain ⟨z,hz,hsum⟩ := choose_terminal (m:=m) (n:=n) (by dsimp [n]; omega)
    (by dsimp [n]; omega) hn k (bitVal cb+bitVal (!c₀))
  have hp (i : Nat) (hI : i<h-1) : (V i+V (i+1))%h=P i := by
    have H := EvenTwoBlockLift.label_correct (j:=i) ha₀ ha hs hI
    simpa only [P,V,h,EvenTwoBlockLift.shifted,Nat.add_zero,←Nat.add_mod] using H
  have hPseam : P (2*n-1)=0 := by simp [P,EvenTwoBlockLift.label,n]
  have hOdd (i : Nat) (hI : i≠2*n-1) : P i%2=1 := by
    change EvenTwoBlockLift.label m a b 0 i%2=1
    rw [EvenTwoBlockLift.label,if_neg hI]
    omega
  have hsep (i j : Nat) (hI : i<h-1) (hJ : j<h-1) (hIJ : i≠j) (H : P i=P j) : z i+z j=1 := by
    have hni : i≠2*n-1 := by
      intro he
      subst i
      have he' := hOdd j hIJ.symm
      rw [hPseam] at H
      omega
    have hnj : j≠2*n-1 := by
      intro he
      subst j
      have he' := hOdd i hIJ
      rw [hPseam] at H
      omega
    change EvenTwoBlockLift.label m a b 0 i=EvenTwoBlockLift.label m a b 0 j at H
    rw [EvenTwoBlockLift.label,EvenTwoBlockLift.label,if_neg hni,if_neg hnj] at H
    have he := Nat.ModEq.add_right_cancel' (b+0+m-a)
      (show Nat.ModEq m (coordinate m n i+(b+0+m-a)) (coordinate m n j+(b+0+m-a)) by
        change (coordinate m n i+(b+0+m-a))%m=(coordinate m n j+(b+0+m-a))%m
        change 2*((coordinate m n i+(b+0+m-a))%m)+1=2*((coordinate m n j+(b+0+m-a))%m)+1 at H
        exact Nat.eq_of_mul_eq_mul_left (by decide : 0<2) (Nat.succ.inj H))
    exact hz.2 _ _ ⟨⟨hI,hni⟩,⟨hJ,hnj⟩,hIJ,he⟩
  have H := lift (s:=2*n-1) hpos (by dsimp [h]; omega) (by dsimp [h,n]; omega)
    V hv hi ho (SameParityPath.endpoints ha₀ ha).2 P hp hPseam (fun i _ e => hOdd i e)
    z hz.1 hsep c₀ cb hsum
  simpa only [V,h,(SameParityPath.endpoints (b:=b) ha₀ ha).1] using H

theorem m_odd_even_distance {m a : Nat} (hm : m%2=1) (ha₀ : 0<a) (ha : a<m) (c₀ cb : Bool) :
    Rainbow (2*m) (encode (2*m) 0 false) (encode (2*m) 0 true)
      (encode (2*m) 0 c₀) (encode (2*m) (2*a) cb) := by
  obtain ⟨b,hb⟩ := EvenSeamChoice.odd_exists (n:=m-a) (a:=0) hm
  exact even_distance_nonhalf ha₀ ha (by omega) hb c₀ cb

#print axioms lift
#print axioms even_distance_nonhalf
#print axioms m_odd_even_distance

end DensePrime.AntipodalZeroSeam
