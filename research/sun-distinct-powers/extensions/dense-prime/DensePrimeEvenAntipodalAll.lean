import DensePrimeEvenOddQuarter
import DensePrimeAntipodalDistanceTwo
import DensePrimeOddIndexCyclicLift
import DensePrimeEvenModFourConnected
import DensePrimeEvenModFourPairs
import DensePrimeC16TwoHole

/-! One antipodal side in even half-order. The zero-seam, odd-index
halfway and four-divisible ladder cases are kept separate. -/
namespace DensePrime.EvenAntipodalAll

open DensePrime.BinaryCarry DensePrime.ProjectionNormalization DensePrime.TwoHoleTransport
open DensePrime.PathSlots

private abbrev NatBoard (n a c : Nat) : Prop :=
  Matching (·+·) (0 : ZMod n) (a : ZMod n) 0 (c : ZMod n)

private theorem both {h : Nat} (hh : 3≤h) :
    Matching (·+·) (0 : ZMod (2*h)) (h : ZMod (2*h)) 0 (h : ZMod (2*h)) := by
  obtain ⟨hi,hj,hr,hc,hz⟩ := DensePrime.BothAntipodal.both_antipodal_rainbow (h:=h) hh
  have H : Rainbow h 0 h 0 h :=
    rainbow_of_index DensePrime.BothAntipodal.row (DensePrime.BothAntipodal.col hh) hi hj hr hc hz
  simpa only [Nat.cast_zero] using
    (residue_matching (h:=h) (a:=0) (b:=h) (d:=0) (e:=h)
      (by omega) (by omega) (by omega) (by omega) H)

private theorem low_zero {h : Nat} (hh : 0<h) {C : ZMod (2*h)}
    (hC : C≠0) (hz : project h C=0) : C=(h : ZMod (2*h)) := by
  obtain ⟨b,hb⟩ := encode_project hh C
  rw [hz,ZMod.val_zero] at hb
  cases b
  · exact False.elim (hC (by simpa [encode] using hb.symm))
  · simpa [encode] using hb.symm

private theorem pos_val {h : Nat} [NeZero h] (C : ZMod h) (hC : C≠0) : 0<C.val := by
  by_contra! H
  have hz : C.val=0 := by omega
  exact hC ((ZMod.natCast_zmod_val C).symm.trans (by simp [hz]))

private theorem val_neg {h : Nat} [NeZero h] {C : ZMod h} (hC : C≠0) :
    (-C).val=h-C.val := by
  have ht := ZMod.val_lt C
  have hp := pos_val C hC
  have E : ((h-C.val : Nat):ZMod h)=-C := by
    rw [Nat.cast_sub (by omega),ZMod.natCast_self,zero_sub,ZMod.natCast_zmod_val]
  rw [← E,ZMod.val_natCast_of_lt (by omega)]

private theorem from_encoded {m c : Nat} (hm : 0<m) (hc : c<2*m) (b : Bool)
    (R : Rainbow (2*m) (encode (2*m) 0 false) (encode (2*m) 0 true)
      (encode (2*m) 0 false) (encode (2*m) c b)) :
    Matching (·+·) (0 : ZMod (2*(2*m))) (2*m : Nat) 0 (encode (2*m) c b : ZMod (2*(2*m))) := by
  have H : Rainbow (2*m) 0 (2*m) 0 (encode (2*m) c b) := by simpa [encode] using R
  simpa only [Nat.cast_zero] using
    (residue_matching (h:=2*m) (a:=0) (b:=2*m) (d:=0) (e:=encode (2*m) c b)
      (by omega) (by omega) (by omega) (encode_lt hc b) H)

private theorem half_odd_index (k : Nat) (b : Bool) :
    let m := 2*(2*k+1)
    Matching (·+·) (0 : ZMod (2*(2*m))) (2*m : Nat) 0 (encode (2*m) m b : ZMod (2*(2*m))) := by
  let g := 2*k+1
  let m := 2*g
  let c : Nat := if b then 6 else 2
  have hb : Matching (·+·) (0 : ZMod 8) (4 : Nat) 0 (c : ZMod 8) := by
    have H : Matching (·+·) (0 : ZMod 8) (4 : Nat) 0 (2 : ZMod 8) :=
      by
        simpa only [Nat.cast_zero,Nat.cast_ofNat] using
          (residue_matching (h:=4) (a:=0) (b:=4) (d:=0) (e:=2) (by decide) (by decide) (by decide) (by decide)
            (DensePrime.AntipodalDistanceTwo.antipodal_gap_two (by decide)))
    cases b
    · exact H
    · have hneg : -(6:ZMod 8)=2 := by decide
      apply flip_projected_column
      simpa only [c,if_true,Nat.cast_ofNat,hneg] using H
  change Matching (·+·) (0 : ZMod (2*(2*m))) (2*m:Nat) 0 (encode (2*m) m b:ZMod (2*(2*m)))
  by_cases hk : k=0
  · subst k
    cases b <;> simpa [m,g,c,encode] using hb
  · have hk' : 0<k := by omega
    have H := DensePrime.OddIndexCyclicLift.cyclic_two_hole (m:=k) (h:=4)
      hk' (by decide) (4:ZMod 8) (c:ZMod 8) (by decide) hb
    have h4 : (4:ZMod 8).val=4 := by decide
    have hcv : (c:ZMod 8).val=c := by
      apply ZMod.val_natCast_of_lt
      cases b <;> simp [c]
    change Matching (·+·) (0:ZMod (g*8))
      ((g*(4:ZMod 8).val:Nat):ZMod (g*8)) 0
      ((g*(c:ZMod 8).val:Nat):ZMod (g*8)) at H
    have hmod : g*8=2*(2*m) := by dsimp [m]; omega
    have hh : g*4=2*m := by dsimp [m]; omega
    have hc : g*c=encode (2*m) m b := by
      cases b <;> simp [c,m,encode] <;> omega
    change NatBoard (g*8) (g*(4:ZMod 8).val) (g*(c:ZMod 8).val) at H
    change NatBoard (2*(2*m)) (2*m) (encode (2*m) m b)
    simpa only [h4,hcv,hmod,hh,hc] using H

private theorem ladder {s N : Nat} (hs : 0<s) (hN : 0<N) (hd : N≤s) (hb : 2≤s) (b : Bool) :
    let m := 2*(s+N)
    Matching (·+·) (0 : ZMod (2*(2*m))) (2*m : Nat) 0 (encode (2*m) (4*N) b : ZMod (2*(2*m))) := by
  let m := 2*(s+N)
  let D := DensePrime.EvenModFourConnected.parameters (A:=0) hs hN (by omega) (by omega)
  have hc := DensePrime.EvenModFourConnected.connected (A:=0) hs hN
    (by omega) (by omega) (by omega)
    (show N<s ∨ (0<0 ∧ 0+3≤s) ∨ (0=0 ∧ s=N ∧ 2≤s) from by
      by_cases he : s=N
      · exact Or.inr (Or.inr ⟨rfl,he,hb⟩)
      · exact Or.inl (by omega))
  have hsep : DensePrime.EvenModFourConnected.anchor s N 0≠2*(2*s) := by
    simp [DensePrime.EvenModFourConnected.anchor] <;> omega
  have R := DensePrime.EvenModFourPairs.rainbow_connected D hsep hc false true false (!b)
    (by intro _; decide)
  have hH : DensePrime.EvenModFourColours.H (2*s) (2*N)=2*m := by dsimp [m,DensePrime.EvenModFourColours.H]; omega
  have hz : DensePrime.EvenModFourConnected.anchor s N 0=0 := by simp [DensePrime.EvenModFourConnected.anchor]
  have H : Rainbow (2*m) (encode (2*m) 0 false) (encode (2*m) 0 true)
      (encode (2*m) 0 false) (encode (2*m) (4*s) (!b)) := by
    simpa only [hH,hz,
      show 2*(2*s)=4*s by omega] using R
  have M := from_encoded (m:=m) (c:=4*s) (by dsimp [m]; omega) (by dsimp [m]; omega) (!b) H
  change Matching (·+·) (0 : ZMod (2*(2*m))) (2*m : Nat) 0 (encode (2*m) (4*N) b : ZMod (2*(2*m)))
  apply flip_projected_column
  have he : (encode (2*m) (4*s) (!b) : ZMod (2*(2*m)))=
      -(encode (2*m) (4*N) b : ZMod (2*(2*m))) := by
    have ez : encode (2*m) (4*s) (!b) + encode (2*m) (4*N) b=2*(2*m) := by
      cases b <;> simp [m,encode] <;> omega
    have ez' : (encode (2*m) (4*s) (!b) : ZMod (2*(2*m)))+
        (encode (2*m) (4*N) b : ZMod (2*(2*m)))=0 := by
      rw [← Nat.cast_add,ez,ZMod.natCast_self]
    have hh := congrArg (fun y : ZMod (2*(2*m)) => y-(encode (2*m) (4*N) b:Nat)) ez'
    simpa only [add_sub_cancel_right,zero_sub] using hh
  rwa [he] at M

/-- Arbitrary antipodal rows, and every nonzero normalized column gap
for an even cyclic half-order 2m, m≥3. -/
theorem normalized {m : Nat} (hm : 3≤m) (C : ZMod (2*(2*m))) (hC : C≠0) :
    Matching (·+·) (0 : ZMod (2*(2*m))) (2*m : Nat) 0 C := by
  letI : NeZero (2*m) := ⟨by omega⟩
  letI : NeZero (2*(2*m)) := ⟨by omega⟩
  by_cases ho : m%2=1
  · have h0 : project (2*m) ((2*m:Nat):ZMod (2*(2*m)))=0 := by
      rw [map_natCast,ZMod.natCast_self]
    have hn : ((2*m:Nat):ZMod (2*(2*m)))≠0 := by
      intro H
      have E := congrArg ZMod.val H
      rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at E
      omega
    exact DensePrime.EvenOddQuarter.normalized ho hm _ C hn hC (Or.inl h0)
  · have he : m%2=0 := by omega
    have norm (D : ZMod (2*(2*m))) (hD : D≠0) (hle : (project (2*m) D).val≤m) :
        Matching (·+·) (0 : ZMod (2*(2*m))) (2*m : Nat) 0 D := by
      by_cases hz : project (2*m) D=0
      · rw [low_zero (by omega) hD hz]
        exact both (by omega)
      · let c := (project (2*m) D).val
        have hp : 0<c := pos_val _ hz
        have hc : c<2*m := ZMod.val_lt _
        obtain ⟨b,hb⟩ := encode_project (by omega : 0<2*m) D
        rw [← hb]
        by_cases hd : c%2=1
        · have H := DensePrime.AntipodalOddDistance.antipodal_odd_distance
            (m:=m) (b:=c/2) (by omega) (by omega) false b
          exact from_encoded (by omega) hc b (by simpa only [show 2*(c/2)+1=c by omega] using H)
        · by_cases h4 : c%4=0
          · let N := c/4
            let s := m/2-N
            have hN : 0<N := by dsimp [N]; omega
            have hs : 0<s := by dsimp [s,N]; omega
            have hsn : N≤s := by dsimp [s,N]; omega
            have hms : m=2*(s+N) := by dsimp [s,N]; omega
            have hnc : c=4*N := by dsimp [N]; omega
            by_cases h2 : 2≤s
            · have H := ladder hs hN hsn h2 b
              change NatBoard (2*(2*(2*(s+N)))) (2*(2*(s+N))) (encode (2*(2*(s+N))) (4*N) b) at H
              change NatBoard (2*(2*m)) (2*m) (encode (2*m) c b)
              simpa only [← hms,← hnc] using H
            · have hm4 : m=4 := by omega
              have hcc : c=4 := by omega
              have aux (m c : Nat) (em : m=4) (ec : c=4) (bit : Bool) :
                  Matching (·+·) (0:ZMod (2*(2*m))) (2*m:Nat) 0
                    (encode (2*m) c bit : ZMod (2*(2*m))) := by
                subst m
                subst c
                apply DensePrime.C16TwoHole.all_two_holes
                · decide
                · cases bit <;> decide
              exact aux m c hm4 hcc b
          · let a := c/2
            have ha : 0<a := by dsimp [a]; omega
            have ha' : a<m := by dsimp [a]; omega
            have hca : 2*a=c := by dsimp [a]; omega
            by_cases hhalf : 2*(m-a)=m
            · let k := m/4
              have hmk : m=2*(2*k+1) := by dsimp [k,a] at *; omega
              have hcm : c=m := by omega
              have H := half_odd_index k b
              change NatBoard (2*(2*(2*(2*k+1)))) (2*(2*(2*k+1))) (encode (2*(2*(2*k+1))) (2*(2*k+1)) b) at H
              change NatBoard (2*(2*m)) (2*m) (encode (2*m) c b)
              rw [hcm]
              simpa only [← hmk] using H
            · have hp : (m-a-1+0)%2=0 := by dsimp [a]; omega
              obtain ⟨w,_,hw⟩ := DensePrime.EvenSeamChoice.even_exact (a:=0) (by omega) he hp
              have H := DensePrime.AntipodalZeroSeam.even_distance_nonhalf ha ha' hhalf
                ((hw w).mpr (Or.inl rfl)) false b
              exact from_encoded (by omega) hc b (by simpa only [hca] using H)
    by_cases hn : (project (2*m) C).val≤m
    · exact norm C hC hn
    · have hp : project (2*m) C≠0 := by
        intro H
        rw [H,ZMod.val_zero] at hn
        omega
      apply flip_projected_column
      apply norm (-C) (fun hz => hC (neg_eq_zero.mp hz))
      rw [map_neg,val_neg hp]
      omega

#print axioms half_odd_index
#print axioms ladder
#print axioms normalized

end DensePrime.EvenAntipodalAll
