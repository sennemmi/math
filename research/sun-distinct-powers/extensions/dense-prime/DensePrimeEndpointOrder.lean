import DensePrimeEndpointProjection
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-! The endpoint gap, and its gcd-normalized small representative in the
cyclic quotient. Rather than computing the exact order of 2, a low order
`d≤7` would directly force `2^(2*d)=1` in the original field. -/
namespace DensePrime.EndpointOrder

open DensePrime.ProjectionNormalization DensePrime.EndpointProjection

private theorem no_prime_factor (p a : Nat) (hp : p.Prime) (ha : a.Prime)
    (hp₁ : 17<p) (hp₈ : p%8=1) (hsmall : a≤17 ∨ a%8≠1) : ¬p∣a := by
  intro H
  rcases (Nat.dvd_prime ha).mp H with e|e
  · exact hp.ne_one e
  · subst p
    omega

/-- An explicit factored table, containing only seven positive even
exponents. This already excludes low additive orders 1 through 7. -/
theorem no_small_even_power (p : Nat) [Fact p.Prime] (hp₁ : 17<p) (hp₈ : p%8=1)
    (d : Nat) (hd₁ : 0<d) (hd₂ : d<8) : (2:ZMod p)^(2*d)≠1 := by
  have H : p.Prime := Fact.out
  have e3 := no_prime_factor p 3 H (by decide) hp₁ hp₈ (by decide)
  have e5 := no_prime_factor p 5 H (by decide) hp₁ hp₈ (by decide)
  have e7 := no_prime_factor p 7 H (by decide) hp₁ hp₈ (by decide)
  have e11 := no_prime_factor p 11 H (by decide) hp₁ hp₈ (by decide)
  have e13 := no_prime_factor p 13 H (by decide) hp₁ hp₈ (by decide)
  have e17 := no_prime_factor p 17 H (by decide) hp₁ hp₈ (by decide)
  have e31 := no_prime_factor p 31 H (by decide) hp₁ hp₈ (by decide)
  have e43 := no_prime_factor p 43 H (by decide) hp₁ hp₈ (by decide)
  have e127 := no_prime_factor p 127 H (by decide) hp₁ hp₈ (by decide)
  have mulN {a b : Nat} (ha : ¬p∣a) (hb : ¬p∣b) : ¬p∣a*b := fun h =>
    (H.dvd_mul.mp h).elim ha hb
  intro hpow
  have hge : 1≤(2:Nat)^(2*d) := Nat.pos_of_ne_zero (pow_ne_zero _ (by decide))
  have hsub : (((2:Nat)^(2*d)-1:Nat):ZMod p)=0 := by
    rw [Nat.cast_sub hge,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one,hpow,sub_self]
  have hdiv := (ZMod.natCast_eq_zero_iff _ _).mp hsub
  interval_cases d
  · exact e3 hdiv
  · exact mulN e3 e5 hdiv
  · exact mulN e3 (mulN e3 e7) hdiv
  · exact mulN (mulN e3 e5) e17 hdiv
  · exact mulN (mulN e3 e11) e31 hdiv
  · exact mulN (mulN (mulN e3 e3) (mulN e5 e7)) e13 hdiv
  · exact mulN (mulN e3 e43) e127 hdiv

/-- A row gap with field ratio 2 or 1/2 has gcd at most h/8 when
p≡1 mod 8 and p>17. The exact ratio orientation is irrelevant. -/
theorem gcd_small {p h : Nat} [Fact p.Prime] (hp₁ : 17<p) (hp₈ : p%8=1)
    (hsize : p-1=2*h)
    (E : ZMod (2*h) ≃ (ZMod p)ˣ) (hE : ∀ x y, E (x+y)=E x*E y)
    (x : ZMod (2*h)) (hr : ((E x : (ZMod p)ˣ):ZMod p)=2 ∨ ((E x : (ZMod p)ˣ):ZMod p)=2⁻¹) :
    8*Nat.gcd ((project h x).val) h≤h := by
  have hh : 0<h := by omega
  letI : NeZero h := ⟨by omega⟩
  let g := Nat.gcd (project h x).val h
  let d := h/g
  have hg : 0<g := Nat.gcd_pos_of_pos_right _ hh
  have hdiv : g∣h := Nat.gcd_dvd_right _ _
  have hgd : g*d=h := by
    change g*(h/g)=h
    rw [Nat.mul_comm]
    exact Nat.div_mul_cancel hdiv
  have hd : 0<d := Nat.pos_of_ne_zero (fun dd => (Nat.ne_of_gt hh) (by
    calc
      h = g*d := hgd.symm
      _ = 0 := by rw [dd,Nat.mul_zero]))
  have hdz : (d:ZMod h)*project h x=0 := by
    obtain ⟨v,hv⟩ := (Nat.gcd_dvd_left (project h x).val h)
    change (project h x).val=g*v at hv
    have H : h∣d*(project h x).val := ⟨v,by
      calc
        d*(project h x).val = d*(g*v) := congrArg (d*·) hv
        _ = (d*g)*v := (Nat.mul_assoc d g v).symm
        _ = h*v := congrArg (·*v) ((Nat.mul_comm d g).trans hgd)⟩
    have Hz := (ZMod.natCast_eq_zero_iff _ _).mpr H
    rw [Nat.cast_mul,ZMod.natCast_zmod_val] at Hz
    exact Hz
  have hproj : project h ((d:ZMod (2*h))*x)=0 := by rw [map_mul,map_natCast,hdz]
  have htop := twice_of_low_zero hh _ hproj
  have hact : (2*d) • x = 0 := by
    rw [nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat,mul_assoc]
    exact htop
  have hE0 : E 0=1 := by
    have H := (hE 0 0).symm
    simp only [zero_add] at H
    exact mul_right_cancel (show E 0*E 0=1*E 0 by simpa only [one_mul] using H)
  have hEn (k : Nat) : E (k • x)=(E x)^k := by
    induction k with
    | zero => simpa only [zero_nsmul,pow_zero] using hE0
    | succ k ih =>
      rw [succ_nsmul,hE,ih]
      first | exact (pow_succ _ _).symm | exact (pow_succ' _ _).symm
  have hpTop : ((E x : (ZMod p)ˣ):ZMod p)^(2*d)=1 := by
    have H := (hEn (2*d)).symm.trans ((congrArg E hact).trans hE0)
    let F : (ZMod p)ˣ →* ZMod p := ⟨⟨fun u => (u:ZMod p), rfl⟩, fun _ _ => rfl⟩
    exact ((F.map_pow (E x) (2*d)).symm).trans (congrArg F H)
  have hbad : (2:ZMod p)^(2*d)=1 := by
    rcases hr with e|e
    · rwa [e] at hpTop
    · rw [e,inv_pow] at hpTop
      exact inv_eq_one.mp hpTop
  have hd₈ : 8≤d := by
    by_contra! Hd
    exact no_small_even_power p hp₁ hp₈ d hd Hd hbad
  change 8*g≤h
  rw [←hgd,Nat.mul_comm 8 g]
  exact Nat.mul_le_mul_left g hd₈

#print axioms no_small_even_power
#print axioms gcd_small

end DensePrime.EndpointOrder
