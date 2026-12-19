import DensePrimePrimeIntervalTwoHole
import DensePrimeOddTwoHoleAll
import DensePrimeEvenEndpointAll
import DensePrimeC6TwoHole

/-! The projected-order classification is used only in the four deleted
unit board. The final statement refers to the actual prime interval
and arbitrary column set, with no case or connectivity parameters. -/
namespace DensePrime

open DensePrime.TwoHoleTransport DensePrime.ProjectionNormalization

private theorem coordinate_zero {p q : Nat} (E : ZMod q ≃ (ZMod p)ˣ)
    (hE : ∀ x y, E (x+y)=E x*E y) : E 0=1 := by
  have H := (hE 0 0).symm
  rw [zero_add] at H
  exact mul_right_cancel (H.trans (one_mul (E 0)).symm)

private theorem coordinate_gap {p q : Nat} (E : ZMod q ≃ (ZMod p)ˣ)
    (hE : ∀ x y, E (x+y)=E x*E y) (a b : (ZMod p)ˣ) :
    E (E.symm b-E.symm a)=b/a := by
  have h : E (E.symm b-E.symm a)*a=b := by
    calc
      E (E.symm b-E.symm a)*a = E (E.symm b-E.symm a)*E (E.symm a) := by rw [E.apply_symm_apply]
      _ = b := by rw [←hE,sub_add_cancel,E.apply_symm_apply]
  calc
    E (E.symm b-E.symm a) = (E (E.symm b-E.symm a)*a)/a := by simp
    _ = b/a := by rw [h]

private theorem centred_gap {p h : Nat} (hh : 0<h) (E : ZMod (2*h) ≃ (ZMod p)ˣ)
    (hE : ∀ x y, E (x+y)=E x*E y) (R : ZMod (2*h)) (hR : R≠0)
    (he : (↑(E R):ZMod p)=-1) : R=(h:ZMod (2*h)) := by
  letI : NeZero (2*h) := ⟨by omega⟩
  have e1 : E (R+R)=1 := by
    rw [hE]
    apply Units.ext
    change (↑(E R):ZMod p)*(↑(E R):ZMod p)=1
    rw [he,neg_mul_neg,one_mul]
  have e : R+R=0 := E.injective (e1.trans (coordinate_zero E hE).symm)
  have hcast : (((2*R.val : Nat)):ZMod (2*h))=0 := by
    rw [show 2*R.val=R.val+R.val by omega,Nat.cast_add,ZMod.natCast_zmod_val]
    exact e
  obtain ⟨k,hk⟩ := (ZMod.natCast_eq_zero_iff _ _).mp hcast
  have x : R.val=h*k := by rw [Nat.mul_assoc] at hk; omega
  have hx : R.val<2*h := ZMod.val_lt R
  have hk2 : k<2 := by
    apply Nat.lt_of_mul_lt_mul_left (a:=h)
    rw [←x,show h*2=2*h by omega]
    exact hx
  have hk0 : k≠0 := by
    intro H
    rw [H,Nat.mul_zero] at x
    apply hR
    exact (ZMod.natCast_zmod_val R).symm.trans (by simp [x])
  exact (ZMod.natCast_zmod_val R).symm.trans (by rw [x,show k=1 by omega,Nat.mul_one])

/-- Actual two missing rows with interval ratio, and any pair of
distinct missing columns. -/
theorem twoHole_allowed_ratio {p : Nat} [Fact p.Prime] (hp : 7≤p)
    (a b c d : (ZMod p)ˣ) (hab : a≠b) (hcd : c≠d)
    (ratio : PrimeIntervalTwoHole.AllowedRatio a b) :
    Matching (·*·) a b c d := by
  by_cases h7 : p=7
  · subst p
    exact DensePrime.C6TwoHole.prime_seven_unconditional a b c d hab hcd
  have prime : p.Prime := Fact.out
  have hpOdd : p%2=1 := (prime.mod_two_eq_one_iff_ne_two).mpr (by omega)
  let h := (p-1)/2
  have hsize : p-1=2*h := by dsimp [h]; omega
  have hh : 0<h := by omega
  have exponents := DensePrime.TwoHolePrimeTransfer.prime_unit_exponents p
  rw [hsize] at exponents
  obtain ⟨E,hE⟩ := exponents
  let x := E.symm a
  let y := E.symm b
  let z := E.symm c
  let w := E.symm d
  let R := y-x
  let C := w-z
  have hyx : y≠x := fun H => hab (E.symm.injective H.symm)
  have hwz : w≠z := fun H => hcd (E.symm.injective H.symm)
  have hR : R≠0 := sub_ne_zero.mpr hyx
  have hC : C≠0 := sub_ne_zero.mpr hwz
  have hr : (↑(E R):ZMod p)=-1 ∨ (↑(E R):ZMod p)=2 ∨ (↑(E R):ZMod p)=2⁻¹ := by
    change (↑(E (E.symm b-E.symm a)):ZMod p)=-1 ∨ _ at ⊢
    rw [coordinate_gap E hE a b]
    exact ratio
  have M : Matching (·+·) 0 R 0 C := by
    by_cases hOdd : h%2=1
    · exact DensePrime.OddTwoHoleAll.all_normalized hOdd R C hR hC
    · obtain ⟨m,em⟩ : ∃ m, h=2*m := ⟨h/2,by omega⟩
      have he : p-1=2*(2*m) := hsize.trans (congrArg (2*·) em)
      -- Keep the classified exponent statement independent of how h was defined.
      have internal (h : Nat) (eh : h=2*m) (E : ZMod (2*h) ≃ (ZMod p)ˣ)
          (hE : ∀ x y, E (x+y)=E x*E y) (R C : ZMod (2*h)) (HR : R≠0) (HC : C≠0)
          (ratio : (↑(E R):ZMod p)=-1 ∨ (↑(E R):ZMod p)=2 ∨ (↑(E R):ZMod p)=2⁻¹) :
          Matching (·+·) 0 R 0 C := by
        subst h
        rcases ratio with hm|other
        · have m3 : 3≤m := by
            by_contra! bad
            have hp9 : p=9 := by omega
            exact (by decide : ¬Nat.Prime 9) (hp9 ▸ prime)
          rw [centred_gap (by omega : 0<2*m) E hE R HR hm]
          exact DensePrime.EvenAntipodalAll.normalized m3 C HC
        · exact DensePrime.EvenEndpointAll.normalized hp he E hE R C HR HC other
      exact internal h em E hE R C hR hC hr
  have B := multiplicative_coordinates E hE (normalize_actual (A:=x) (B:=y) (C:=z) (D:=w) M)
  simpa only [x,y,z,w,Equiv.apply_symm_apply] using B

/-- For every prime p≥7, every legal interval of length p−3 and every
p−3-element subset of nonzero columns have an actual rainbow matching. -/
theorem twoHole_all_primes {p r : Nat} [Fact p.Prime] (hp : 7≤p)
    (hr : r+(p-3)≤p-1) (X : Finset (ZMod p)ˣ) (hX : X.card=p-3) :
    ∃ f : PrimeIntervalTwoHole.Interval p r → {x : (ZMod p)ˣ // x∈X},
      Function.Bijective f ∧ Function.Injective (fun i => i.val*(f i).val) :=
  PrimeIntervalTwoHole.interval_matching hp hr X hX
    (fun a b c d hab hcd ratio => twoHole_allowed_ratio hp a b c d hab hcd ratio)

#print axioms twoHole_allowed_ratio
#print axioms twoHole_all_primes

end DensePrime
