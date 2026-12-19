import DensePrimeEndpointOrder
import Mathlib.Data.ZMod.Units

/-! The gap can be replaced by an actual positive divisor of the projected
order using a unit of the full cyclic group. The prime endpoint bound is
deduced from the original field ratio, not from a changed ratio. -/
namespace DensePrime.TwoHoleGcdScaling

open DensePrime.TwoHoleTransport DensePrime.ProjectionNormalization
open DensePrime.EndpointProjection DensePrime.EndpointOrder

def scale {n : Nat} (u : (ZMod n)ˣ) : ZMod n ≃ ZMod n where
  toFun x := x*(u:ZMod n)
  invFun x := x*(↑u⁻¹:ZMod n)
  left_inv x := by simp [mul_assoc]
  right_inv x := by simp [mul_assoc]

theorem scale_matching {n : Nat} (u : (ZMod n)ˣ) {a b c d : ZMod n}
    (H : Matching (·+·) a b c d) :
    Matching (·+·) (a*(u:ZMod n)) (b*(u:ZMod n)) (c*(u:ZMod n)) (d*(u:ZMod n)) :=
  transport (scale u) (scale u) (scale u) (scale u).injective
    (fun x y => add_mul x y (u:ZMod n)) H

theorem unscale_normalized {n : Nat} (u : (ZMod n)ˣ) (R C : ZMod n)
    (H : Matching (·+·) 0 (R*(u:ZMod n)) 0 (C*(u:ZMod n))) : Matching (·+·) 0 R 0 C := by
  simpa [mul_assoc] using scale_matching u⁻¹ H

theorem normalized_divisor {h : Nat} (hh : 0<h) (R : ZMod (2*h)) (hR : project h R≠0) :
    ∃ (d : Nat) (u : (ZMod (2*h))ˣ), 0<d ∧ d<h ∧ d∣h ∧ project h (R*(u:ZMod (2*h)))=(d:ZMod h) := by
  letI : NeZero h := ⟨by omega⟩
  letI : NeZero (2*h) := ⟨by omega⟩
  obtain ⟨d,hd,v,hv,he⟩ := ZMod.eq_unit_mul_divisor (project h R)
  obtain ⟨w,hw⟩ := hv
  subst v
  have mdiv : h∣2*h := dvd_mul_left h 2
  obtain ⟨u,hu⟩ := ZMod.unitsMap_surjective mdiv w⁻¹
  have HD : d≠0 := by
    intro e
    apply hR
    simpa [e] using he
  have hD : d<h := by
    have hdL := Nat.le_of_dvd hh hd
    by_contra! e
    have eq : d=h := by omega
    apply hR
    simpa [eq] using he
  refine ⟨d,u,by omega,hD,hd,?_⟩
  have HC : project h (u:ZMod (2*h))=(↑w⁻¹:ZMod h) := by
    change (↑(ZMod.unitsMap mdiv u):ZMod h)=(↑w⁻¹:ZMod h)
    rw [hu]
  rw [map_mul,he,HC]
  calc
    (w:ZMod h)*(d:ZMod h)*(↑w⁻¹:ZMod h) =
        (d:ZMod h)*((w:ZMod h)*(↑w⁻¹:ZMod h)) := by ac_rfl
    _ = (d:ZMod h) := by simp

/-- Killing the normalized representative in the projected group gives
a corresponding even power identity in the field before scaling. -/
theorem power_of_divisor {p h d : Nat} [Fact p.Prime] (hh : 0<h)
    (E : ZMod (2*h) ≃ (ZMod p)ˣ) (hE : ∀ x y, E (x+y)=E x*E y)
    (R : ZMod (2*h)) (u : (ZMod (2*h))ˣ)
    (he : project h (R*(u:ZMod (2*h)))=(d:ZMod h)) (hd : d∣h)
    (hr : ((E R:(ZMod p)ˣ):ZMod p)=2 ∨ ((E R:(ZMod p)ˣ):ZMod p)=2⁻¹) :
    (2:ZMod p)^(2*(h/d))=1 := by
  let k := h/d
  have hk : k*d=h := Nat.div_mul_cancel hd
  have HH : project h (((k:ZMod (2*h))*R)*(u:ZMod (2*h)))=0 := by
    rw [mul_assoc,map_mul,map_natCast,he,←Nat.cast_mul,hk,ZMod.natCast_self]
  have H0 : project h ((k:ZMod (2*h))*R)=0 := by
    rw [map_mul] at HH
    let z := project h ((k:ZMod (2*h))*R)
    let v : (ZMod h)ˣ := Units.map (project h).toMonoidHom u
    have H' : z*(v:ZMod h)=0 := HH
    calc
      z = z*((v:ZMod h)*(↑v⁻¹:ZMod h)) := by simp
      _ = 0 := by rw [←mul_assoc,H',zero_mul]
  have H2 := twice_of_low_zero hh ((k:ZMod (2*h))*R) H0
  have hact : (2*k) • R=0 := by
    rw [nsmul_eq_mul,Nat.cast_mul,mul_assoc]
    exact H2
  have hE0 : E 0=1 := by
    have H := (hE 0 0).symm
    simp only [zero_add] at H
    exact mul_right_cancel (show E 0*E 0=1*E 0 by simpa only [one_mul] using H)
  have powE (t : Nat) : E (t • R)=(E R)^t := by
    induction t with
    | zero => simpa only [zero_nsmul,pow_zero] using hE0
    | succ t ih => rw [succ_nsmul,hE,ih,pow_succ]
  have htop : ((E R:(ZMod p)ˣ):ZMod p)^(2*k)=1 := by
    have e := (powE (2*k)).symm.trans ((congrArg E hact).trans hE0)
    simpa only [Units.val_pow_eq_pow_val,Units.val_one] using
      congrArg (fun z : (ZMod p)ˣ => (z : ZMod p)) e
  rcases hr with e|e
  · rwa [e] at htop
  · rw [e,inv_pow] at htop
    exact inv_eq_one.mp htop

theorem prime_small_divisor {p h d : Nat} [Fact p.Prime] (hh : 0<h)
    (hp : 17<p) (h8 : p%8=1) (E : ZMod (2*h) ≃ (ZMod p)ˣ) (hE : ∀ x y, E (x+y)=E x*E y)
    (R : ZMod (2*h)) (u : (ZMod (2*h))ˣ)
    (he : project h (R*(u:ZMod (2*h)))=(d:ZMod h)) (hd : d∣h)
    (hr : ((E R:(ZMod p)ˣ):ZMod p)=2 ∨ ((E R:(ZMod p)ˣ):ZMod p)=2⁻¹) :
    8*d≤h := by
  have hpow := power_of_divisor hh E hE R u he hd hr
  have hprod := Nat.div_mul_cancel hd
  have hpos : 0<h/d := by
    by_cases H : h/d=0
    · rw [H,zero_mul] at hprod
      omega
    · exact Nat.pos_of_ne_zero H
  have hD : 8≤h/d := by
    by_contra! H
    exact no_small_even_power p hp h8 (h/d) hpos H hpow
  rw [←hprod]
  exact Nat.mul_le_mul_right d hD

#print axioms scale_matching
#print axioms normalized_divisor
#print axioms power_of_divisor
#print axioms prime_small_divisor

end DensePrime.TwoHoleGcdScaling
