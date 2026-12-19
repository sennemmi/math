import DensePrimeEvenAntipodalAll
import DensePrimeEvenModFourDispatch
import DensePrimeEvenEqualPrimeTransfer
import DensePrimeEndpointEvenProjection
import DensePrimeTwoHoleGcdScaling
import DensePrimeC16TwoHole

/-! Prime endpoint dispatcher for even projected order. Work in jointly
scaled exponent coordinates, retaining the original field ratio for the
small-order exclusions. -/
namespace DensePrime.EvenEndpointAll

open DensePrime.TwoHoleTransport DensePrime.ProjectionNormalization
open DensePrime.BinaryCarry DensePrime.EvenDistinctBasic
open DensePrime.TwoHoleGcdScaling
open DensePrime.EndpointProjection

private theorem two_pow_sixteen_97 : (2 : ZMod 97) ^ (16:Nat) ≠ 1 := by decide

theorem normalized {p m : Nat} [Fact p.Prime] (hp : 7≤p)
    (hsize : p-1=2*(2*m)) (E : ZMod (2*(2*m)) ≃ (ZMod p)ˣ)
    (hE : ∀ x y, E (x+y)=E x*E y)
    (R C : ZMod (2*(2*m))) (hR : R≠0) (hC : C≠0)
    (ratio : (↑(E R):ZMod p)=2 ∨ (↑(E R):ZMod p)=2⁻¹) :
    Matching (·+·) 0 R 0 C := by
  by_cases msmall : m<3
  · have Hm : m=2 := by omega
    have hp' : p=9 := by omega
    exact ((by decide : ¬Nat.Prime 9) (hp' ▸ (Fact.out : p.Prime))).elim
  have m3 : 3≤m := by omega
  by_cases mo : m%2=1
  · exact DensePrime.EvenOddQuarter.normalized mo m3 R C hR hC
      (Or.inr (ratio_double_low_ne_zero hp hsize E hE R ratio))
  have me : m%2=0 := by omega
  have m4 : 4≤m := by omega
  have h8 : p%8=1 := by omega
  by_cases h17 : p=17
  · have eq : m=4 := by omega
    subst m
    exact DensePrime.C16TwoHole.all_two_holes 0 R 0 C hR.symm hC.symm
  have hp' : 17<p := by omega
  let h := 2*m
  letI : NeZero h := ⟨by dsimp [h]; omega⟩
  have hh : 0<h := by dsimp [h]; omega
  have rowLow := (ratio_low_ne_zero_or_half hp hsize E hE R ratio).1
  obtain ⟨d,u,hd,hdh,hdvd,hu⟩ := normalized_divisor hh R rowLow
  let R' := R*(u:ZMod (2*h))
  let C' := C*(u:ZMod (2*h))
  have hdL := prime_small_divisor hh hp' h8 E hE R u hu hdvd ratio
  have hdE : d%2=0 := by
    have H := DensePrime.EndpointEvenProjection.scaled_ratio_projection_even h8 hsize E hE R ratio
      (project h (u:ZMod (2*h)))
    change (project h R * project h (u:ZMod (2*h))).val%2=0 at H
    rw [←map_mul,hu,ZMod.val_natCast_of_lt hdh] at H
    exact H
  have primeH : Nat.Prime (2*h+1) := by
    have eq : 2*h+1=p := by dsimp [h]; omega
    rw [eq]
    exact Fact.out
  have h20 : 20≤h := by
    by_contra! H
    have eq : h=16 := by dsimp [h] at hdL H ⊢; omega
    rw [eq] at primeH
    exact (by decide : ¬Nat.Prime (2*16+1)) primeH
  have h48 : h=48 → d≠6 := by
    intro hh48 he
    have hp97 : p=97 := by dsimp [h] at hh48; omega
    have H' := power_of_divisor hh E hE R u hu hdvd ratio
    rw [hh48,he] at H'
    subst p
    exact two_pow_sixteen_97 H'
  have hR' : R'≠0 := by
    have hE' := (scale u).injective
    intro H
    have e : scale u R=scale u 0 := by change R'=0*(u:ZMod (2*h)); simpa using H
    exact hR (hE' e)
  have hC' : C'≠0 := by
    have hE' := (scale u).injective
    intro H
    have e : scale u C=scale u 0 := by change C'=0*(u:ZMod (2*h)); simpa using H
    exact hC (hE' e)
  apply unscale_normalized u R C
  change Matching (·+·) 0 R' 0 C'
  by_cases hcz : project h C'=0
  · have hcA := low_zero_eq_antipodal hh hC' hcz
    rw [hcA]
    exact transpose_add (DensePrime.EvenAntipodalAll.normalized m3 R' hR')
  have hR'low : project h R'≠0 := by
    change project h R'=(d:ZMod h) at hu
    rw [hu]
    intro H
    have H' := congrArg ZMod.val H
    rw [ZMod.val_natCast_of_lt hdh,ZMod.val_zero] at H'
    omega
  by_cases co : (project h C').val%2=1
  · have hd' : (project h R').val%2=0 := by
      rw [show project h R'=(d:ZMod h) from hu,ZMod.val_natCast_of_lt hdh]
      exact hdE
    exact mixed (by omega) R' C' hR'low hd' co
  have even_col : (project h C').val%2=0 := by omega
  have solve (Y : ZMod (2*h)) (hY : Y≠0) (c : Nat) (hc : 0<c)
      (hcL : c≤m) (hc₂ : c%2=0) (hYlow : project h Y=(c:ZMod h)) :
      Matching (·+·) 0 R' 0 Y := by
    by_cases hdc : d=c
    · have nehalf : project h R'≠(m:ZMod h) := by
        rw [show project h R'=(d:ZMod h) from hu]
        intro e
        have ev := congrArg ZMod.val e
        rw [ZMod.val_natCast_of_lt hdh,ZMod.val_natCast_of_lt (by dsimp [h]; omega : m<h)] at ev
        dsimp [h] at hdL
        omega
      have double_ne : 2*project h R'≠0 := by
        rw [show project h R'=(d:ZMod h) from hu,←Nat.cast_ofNat (R:=ZMod h) (n:=2),←Nat.cast_mul]
        intro e
        have ev := congrArg ZMod.val e
        rw [ZMod.val_natCast_of_lt (by omega : 2*d<h),ZMod.val_zero] at ev
        omega
      exact DensePrime.EvenEqualPrimeTransfer.equal_or_opposite m3 R' Y hR' hY
        hR'low nehalf double_ne (Or.inl (by rw [hu,hYlow,hdc]))
    · by_cases residue : d%4=c%4
      · exact DensePrime.EvenModFourDispatch.same_mod_four (by dsimp [h]; omega) primeH
          h20 hd hdE hdvd hdL hc hc₂ (by dsimp [h]; omega) residue hdc h48 R' Y hu hYlow
      · exact different_mod_four me hd hc (by dsimp [h] at hdL; omega) hcL hdE hc₂ residue R' Y hu hYlow
  let c := (project h C').val
  have hc : 0<c := val_pos hcz
  have hcH : c<h := ZMod.val_lt _
  by_cases Hsmall : c≤m
  · exact solve C' hC' c hc Hsmall even_col (ZMod.natCast_zmod_val _).symm
  · apply flip_projected_column
    have hcfl : (project h (-C')).val=h-c := by rw [map_neg,neg_rep hcz]
    have Hc : 0<h-c := by omega
    have Hc' : h-c≤m := by dsimp [h] at *; omega
    have He : (h-c)%2=0 := by change c%2=0 at even_col; dsimp [h] at *; omega
    exact solve (-C') (neg_ne_zero.mpr hC') (h-c) Hc Hc' He
      (by rw [←hcfl,ZMod.natCast_zmod_val])

#print axioms normalized

end DensePrime.EvenEndpointAll
