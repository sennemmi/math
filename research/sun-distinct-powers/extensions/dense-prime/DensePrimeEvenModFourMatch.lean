import DensePrimeEvenModFourConnected
import DensePrimeEvenModFourPairs
import DensePrimeProjectionNormalization

/-! From concrete positive mod-four parameters to a true cyclic
matching with arbitrary actual high bits. -/
namespace DensePrime.EvenModFourMatch

open DensePrime.TwoHoleTransport DensePrime.ProjectionNormalization
open DensePrime.BinaryCarry
open DensePrime.EvenModFourColours DensePrime.EvenModFourConnected
open DensePrime.EvenModFourPairs

theorem rotated_match {s N A : Nat} (hs : 0<s) (hN : 0<N)
    (hA₀ : 0<A) (hA : A<N) (hAs : A<s) (hD : N-s≤A)
    (large : N<s ∨ A+3≤s)
    (R C : ZMod (2*(2*(2*s+2*N))))
    (hR : project (2*(2*s+2*N)) R=(2*A:Nat))
    (hC : project (2*(2*s+2*N)) C=-((4*N-2*A:Nat):ZMod (2*(2*s+2*N)))) :
    Matching (·+·) 0 R 0 C := by
  let h := H (2*s) (2*N)
  let r := anchor s N A
  letI : NeZero h := ⟨by dsimp [h,H]; omega⟩
  let D := parameters hs hN hA hAs
  have hr : r=h-2*A := by
    dsimp [r,h,H,anchor]
    rw [if_neg (by omega : A≠0)]
    omega
  have hr0 : r≠0 := by dsimp [h,H] at hr; omega
  have hrL : r<h := D.hr
  have projectR : project h (-R)=(r:ZMod h) := by
    rw [map_neg,hR,hr,Nat.cast_sub (by dsimp [h,H]; omega),ZMod.natCast_self,zero_sub]
  have projectC : project h (C-R)=(4*s:Nat) := by
    rw [map_sub,hC,hR]
    have e : ((4*N-2*A:Nat):ZMod h)+(2*A:Nat)=(4*N:Nat) := by
      rw [←Nat.cast_add,show 4*N-2*A+2*A=4*N by omega]
    rw [sub_eq_add_neg,←neg_add,e]
    have hH : 4*s+4*N=h := by dsimp [h,H]; omega
    have HH : ((4*s:Nat):ZMod h)+(4*N:Nat)=0 := by
      rw [←Nat.cast_add,hH,ZMod.natCast_self]
    exact (neg_eq_iff_add_eq_zero).2 (by simpa only [add_comm] using HH)
  obtain ⟨br,hbr⟩ := encode_project (by dsimp [h,H]; omega : 0<h) (-R)
  obtain ⟨bc,hbc⟩ := encode_project (by dsimp [h,H]; omega : 0<h) (-R)
  obtain ⟨ba,hba⟩ := encode_project (by dsimp [h,H]; omega : 0<h) (C-R)
  rw [projectR,ZMod.val_natCast_of_lt hrL] at hbr hbc
  have hca : 4*s<h := by dsimp [h,H]; omega
  rw [projectC,ZMod.val_natCast_of_lt hca] at hba
  have K := rainbow_connected D (anchor_not_col hs hN hA)
    (connected hs hN hA hAs hD (large.imp_right (fun H => Or.inl ⟨hA₀,H⟩)))
    br false bc ba (by intro eq; exact (hr0 eq).elim)
  have K' : PathSlots.Rainbow h (encode h r br) (encode h 0 false)
      (encode h r bc) (encode h (4*s) ba) := by
    simpa only [show 2*(2*s)=4*s by omega] using K
  have KK := residue_matching (encode_lt hrL br) (encode_lt (by dsimp [h,H]; omega : 0<h) false)
    (encode_lt hrL bc) (encode_lt hca ba) K' 
  change Matching (·+·) (encode h r br:ZMod (2*h)) (encode h 0 false:ZMod (2*h))
    (encode h r bc:ZMod (2*h)) (encode h (4*s) ba:ZMod (2*h)) at KK
  rw [hbr,hbc,hba] at KK
  have KQ : Matching (·+·) (-R) 0 (-R) (C-R) := by simpa [encode] using KK
  simpa using translate R R KQ

#print axioms rotated_match

end DensePrime.EvenModFourMatch
