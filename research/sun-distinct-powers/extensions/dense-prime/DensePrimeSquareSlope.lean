import DensePrimeQuadraticEnvelope
import DensePrimePrimitiveLine
import Mathlib.Data.Int.GCD
import Mathlib.Tactic.LinearCombination

/-! A square modular trace with two points yields its positively
oriented short primitive direction and the exact line load bound.
The small-integer unit condition is an explicit arithmetic input. -/
namespace DensePrime.SquareSlope

open DensePrime.QuadraticEnvelope DensePrime.PrimitiveLine

private theorem gcd_represent {x y : ℤ} (hx : 0<x) (hy : y≠0) :
    ∃ (g : Nat) (a b u v : ℤ), 0<g ∧ x=(g:ℤ)*a ∧ y=(g:ℤ)*b ∧
      0<a ∧ b≠0 ∧ u*a+v*b=1 ∧ (g:ℤ)≤x ∧ |a|≤|x| ∧ |b|≤|y| := by
  let g := x.gcd y
  have hg : 0<g := Nat.gcd_pos_of_pos_left _ (Int.natAbs_pos.mpr (ne_of_gt hx))
  have hgZ : 0<(g:ℤ) := by exact_mod_cast hg
  obtain ⟨a,ha⟩ := Int.gcd_dvd_left x y
  obtain ⟨b,hb⟩ := Int.gcd_dvd_right x y
  change x=(g:ℤ)*a at ha
  change y=(g:ℤ)*b at hb
  have ha₀ : 0<a := by
    by_contra! H
    have h := mul_nonpos_of_nonneg_of_nonpos hgZ.le H
    linarith only [ha,hx,h]
  have hb₀ : b≠0 := by intro H; apply hy; rw [hb,H,mul_zero]
  let u := x.gcdA y
  let v := x.gcdB y
  have HG : (g:ℤ)=(g:ℤ)*(u*a+v*b) := by
    calc
      (g:ℤ) = x*u+y*v := Int.gcd_eq_gcd_ab x y
      _ = (g:ℤ)*(u*a+v*b) := by rw [ha,hb]; ring
  have UB : u*a+v*b=1 := by
    apply mul_left_cancel₀ (ne_of_gt hgZ)
    simpa only [mul_one] using HG.symm
  have hg1 : (1:ℤ)≤g := by omega
  have ha1 : (1:ℤ)≤a := by omega
  have hx' : (g:ℤ)≤x := by
    rw [ha]
    exact le_mul_of_one_le_right hgZ.le ha1
  have hAA : |a|≤|x| := by
    rw [ha,abs_mul,abs_of_nonneg hgZ.le]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hg1 (abs_nonneg a)
  have hBB : |b|≤|y| := by
    rw [hb,abs_mul,abs_of_nonneg hgZ.le]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hg1 (abs_nonneg b)
  exact ⟨g,a,b,u,v,hg,ha,hb,ha₀,hb₀,UB,hx',hAA,hBB⟩

theorem trace_direction {d : Nat} {s : ℤ} {P : Finset Point} {p q : Point}
    (hs : 0≤s) (hd : s*s<(d:ℤ)) (hp : p∈P) (hq : q∈P)
    (hpq : p.1<q.1) (h₂ : p.2≠q.2)
    (H : ∀ x∈P, box s x)
    (z offset : ZMod d)
    (hz : ∀ x∈P, (x.2:ZMod d)=z*(x.1:ZMod d)+offset)
    (hunit : ∀ a : ℤ, 0<a → a≤s → IsUnit (a:ZMod d)) :
    ∃ a b : ℤ, 0<a ∧ b≠0 ∧ |a|≤s ∧ |b|≤s ∧
      (∃ u v : ℤ, u*a+v*b=1) ∧ (b:ZMod d)=z*(a:ZMod d) ∧
      ((P.card:ℤ)-1)*max |a| |b|≤s := by
  let x := q.1-p.1
  let y := q.2-p.2
  have xP : 0<x := by dsimp [x]; omega
  have yN : y≠0 := by dsimp [y]; omega
  obtain ⟨g,a,b,u,v,hg,ha,hb,ha₀,hb₀,hbez,hgx,hax,hby⟩ := gcd_represent xP yN
  obtain ⟨hp₁,hp₂,hp₃,hp₄⟩ := H p hp
  obtain ⟨hq₁,hq₂,hq₃,hq₄⟩ := H q hq
  have hx : |x|≤s := by rw [abs_of_nonneg xP.le]; dsimp [x]; omega
  have hy : |y|≤s := by rw [abs_le]; dsimp [y]; omega
  have hgZ : (0:ℤ)<g := by exact_mod_cast hg
  have hunitG : IsUnit (g:ZMod d) := by
    simpa only [Int.cast_natCast] using hunit (g:ℤ) hgZ (by
      have ho : x≤s := (le_abs_self x).trans hx
      exact hgx.trans ho)
  have hzEq : (b:ZMod d)=z*(a:ZMod d) := by
    have e : (y:ZMod d)=z*(x:ZMod d) := by
      change ((q.2-p.2:ℤ):ZMod d)=z*((q.1-p.1:ℤ):ZMod d)
      rw [Int.cast_sub,Int.cast_sub,hz q hq,hz p hp]
      ring
    rw [ha,hb,Int.cast_mul,Int.cast_mul,Int.cast_natCast] at e
    apply hunitG.mul_left_cancel
    calc
      (g:ZMod d)*(b:ZMod d) = z*((g:ZMod d)*(a:ZMod d)) := e
      _ = (g:ZMod d)*(z*(a:ZMod d)) := by ring
  have hl (w : Point) (hw : w∈P) : a*(w.2-p.2)=b*(w.1-p.1) := by
    have e := modular_affine_collinear hs hd (H p hp) (H q hq) (H w hw) z offset
      (hz p hp) (hz q hq) (hz w hw)
    change x*(w.2-p.2)-(w.1-p.1)*y=0 at e
    rw [ha,hb] at e
    apply mul_left_cancel₀ (ne_of_gt hgZ)
    linear_combination e
  refine ⟨a,b,ha₀,hb₀,hax.trans hx,hby.trans hy,⟨u,v,hbez⟩,hzEq,?_⟩
  exact card_line (o:=p) hs hbez H hl

theorem same_direction_same_slope {d : Nat} {a b : ℤ} {z w : ZMod d}
    (ha : IsUnit (a:ZMod d)) (hz : (b:ZMod d)=z*(a:ZMod d))
    (hw : (b:ZMod d)=w*(a:ZMod d)) : z=w :=
  ha.mul_right_cancel (hz.symm.trans hw)

#print axioms trace_direction
#print axioms same_direction_same_slope

end DensePrime.SquareSlope
