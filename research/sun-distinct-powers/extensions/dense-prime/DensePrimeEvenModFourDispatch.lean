import DensePrimeEvenModFourMatch
import DensePrimeEvenModFourParameters
import DensePrimeTwoHoleSmallMatching
import DensePrimeEvenDistinctBasic

/-! The two certified small exceptions and the large concrete ladder
give the entire positive congruent-even-mod-four branch. -/
namespace DensePrime.EvenModFourDispatch

open DensePrime.EvenModFourParameters DensePrime.TwoHoleTransport
open DensePrime.ProjectionNormalization DensePrime.BinaryCarry
open DensePrime.EvenDistinctBasic

private theorem board20 (R C : ZMod (2*20))
    (hr : project 20 R=2) (hc : project 20 C=10) : Matching (·+·) 0 R 0 C := by
  obtain ⟨br,hbr⟩ := encode_project (by decide : 0<20) R
  obtain ⟨bc,hbc⟩ := encode_project (by decide : 0<20) C
  rw [hr,show (2:ZMod 20).val=2 by decide] at hbr
  rw [hc,show (10:ZMod 20).val=10 by decide] at hbc
  have H := DensePrime.TwoHoleSmallMatching.actual20 br bc
  change Matching (·+·) 0 (encode 20 2 br:ZMod (2*20)) 0
    (encode 20 10 bc:ZMod (2*20)) at H
  rwa [hbr,hbc] at H

private theorem board36 (R C : ZMod (2*36))
    (hr : project 36 R=4) (hc : project 36 C=16) : Matching (·+·) 0 R 0 C := by
  obtain ⟨br,hbr⟩ := encode_project (by decide : 0<36) R
  apply flip_projected_column
  obtain ⟨bc,hbc⟩ := encode_project (by decide : 0<36) (-C)
  rw [hr,show (4:ZMod 36).val=4 by decide] at hbr
  rw [map_neg,hc,show (-(16:ZMod 36)).val=20 by decide] at hbc
  have H := DensePrime.TwoHoleSmallMatching.actual36 br bc
  change Matching (·+·) 0 (encode 36 4 br:ZMod (2*36)) 0
    (encode 36 20 bc:ZMod (2*36)) at H
  rwa [hbr,hbc] at H

private theorem board_general {h u v s n a : Nat} (hsize : h=2*(2*s+2*n))
    (ua : u=2*a) (vb : v=4*n-2*a)
    (hs : 0<s) (hn : 0<n) (ha : 0<a) (haN : a<n) (haS : a<s) (hd : n-s≤a)
    (regime : n<s ∨ a+3≤s) (R C : ZMod (2*h))
    (hR : project h R=(u:ZMod h)) (hC : project h C=(v:ZMod h)) :
    Matching (·+·) 0 R 0 C := by
  subst h
  apply flip_projected_column
  exact DensePrime.EvenModFourMatch.rotated_match hs hn ha haN haS hd regime R (-C)
    (by rw [hR,ua]) (by rw [map_neg,hC,vb])

private theorem oriented {h d c : Nat} (hh : h%4=0) (hp : Nat.Prime (2*h+1))
    (hmin : 20≤h) (hd : 0<d) (hd₂ : d%2=0) (hdvd : d∣h) (hdL : 8*d≤h)
    (hc : 0<c) (hc₂ : c%2=0) (hcL : 2*c≤h) (hmod : d%4=c%4) (hne : d≠c)
    (hex : h=48 → d≠6) (R C : ZMod (2*h))
    (hR : project h R=(alpha d c:ZMod h)) (hC : project h C=(big d c:ZMod h)) :
    Matching (·+·) 0 R 0 C := by
  rcases ladder_or_exception hp hh hmin hd hd₂ hdvd hdL hc hc₂ hcL hmod hne hex with regular|small
  · obtain ⟨hs,hn,hAN,hAS,hD⟩ := base_bounds hh hd hc hdL hcL hd₂ hc₂ hmod hne
    let s := S h d c
    let n := N d c
    let a := A d c
    have hdB : 2*big d c≤h := by
      unfold big
      rcases le_total d c with h|h
      · rwa [Nat.max_eq_right h]
      · rw [Nat.max_eq_left h]; omega
    have haB : alpha d c≤big d c := (min_le_left d c).trans (le_max_left d c)
    have ha₂ : alpha d c%2=0 := by
      unfold alpha
      rcases le_total d c with h|h
      · rwa [Nat.min_eq_left h]
      · rwa [Nat.min_eq_right h]
    have hsum : (alpha d c+big d c)%4=0 := by
      unfold alpha big
      rcases le_total d c with h|h
      · rw [Nat.min_eq_left h,Nat.max_eq_right h]; omega
      · rw [Nat.min_eq_right h,Nat.max_eq_left h]; omega
    have hpos : 0<a := by
      have haP : 0<alpha d c := by
        unfold alpha
        rcases le_total d c with h|h
        · rwa [Nat.min_eq_left h]
        · rwa [Nat.min_eq_right h]
      dsimp [a,A]; omega
    have hU : alpha d c=2*a := by dsimp [a,A]; omega
    have hV : big d c=4*n-2*a := by dsimp [n,N]; omega
    have hH : h=2*(2*s+2*n) := by dsimp [s,n,S,N]; omega
    exact board_general hH hU hV hs hn hpos hAN hAS hD regular R C hR hC
  · rcases small with ⟨h20,α,B⟩|⟨h36,α,B⟩
    · subst h
      rw [α] at hR
      rw [B] at hC
      exact board20 R C hR hC
    · subst h
      rw [α] at hR
      rw [B] at hC
      exact board36 R C hR hC

theorem same_mod_four {h d c : Nat} (hh : h%4=0) (hp : Nat.Prime (2*h+1))
    (hmin : 20≤h) (hd : 0<d) (hd₂ : d%2=0) (hdvd : d∣h) (hdL : 8*d≤h)
    (hc : 0<c) (hc₂ : c%2=0) (hcL : 2*c≤h) (hmod : d%4=c%4) (hne : d≠c)
    (hex : h=48 → d≠6) (R C : ZMod (2*h))
    (hR : project h R=(d:ZMod h)) (hC : project h C=(c:ZMod h)) :
    Matching (·+·) 0 R 0 C := by
  rcases le_total d c with h | h
  · apply oriented hh hp hmin hd hd₂ hdvd hdL hc hc₂ hcL hmod hne hex R C
    · simpa only [alpha,Nat.min_eq_left h] using hR
    · simpa only [big,Nat.max_eq_right h] using hC
  · apply transpose_add
    apply oriented hh hp hmin hd hd₂ hdvd hdL hc hc₂ hcL hmod hne hex C R
    · simpa only [alpha,Nat.min_eq_right h] using hC
    · simpa only [big,Nat.max_eq_left h] using hR

#print axioms same_mod_four

end DensePrime.EvenModFourDispatch
