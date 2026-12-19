import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Lean.Elab.Tactic.Omega

/-! The geometric step of the quadratic-envelope argument. A triangle in
an integer square has determinant at most the square width squared; apply
that inequality to points on an affine modular line. -/

namespace DensePrime.QuadraticEnvelope

abbrev Point := ℤ × ℤ

def box (s : ℤ) (x : Point) : Prop := 0≤x.1 ∧ x.1≤s ∧ 0≤x.2 ∧ x.2≤s

def triangle (x y z : Point) : ℤ :=
  (y.1-x.1)*(z.2-x.2) - (z.1-x.1)*(y.2-x.2)

private theorem ordered_triangle {s : ℤ} {x y z : Point}
    (hs : 0≤s) (hx : box s x) (hy : box s y) (hz : box s z)
    (hxy : x.1≤y.1) (hyz : y.1≤z.1) : |triangle x y z| ≤ s*s := by
  rcases hx with ⟨hx₀,hx₁,hx₂,hx₃⟩
  rcases hy with ⟨hy₀,hy₁,hy₂,hy₃⟩
  rcases hz with ⟨hz₀,hz₁,hz₂,hz₃⟩
  let a := y.1-x.1
  let b := z.1-y.1
  have ha : 0≤a := by dsimp [a]; omega
  have hb : 0≤b := by dsimp [b]; omega
  have hsum : a+b≤s := by dsimp [a,b]; omega
  have hA : (-(a*s)≤a*(z.2-y.2)) ∧ a*(z.2-y.2)≤a*s := by
    have l := mul_le_mul_of_nonneg_left (by omega : -s≤z.2-y.2) ha
    have r := mul_le_mul_of_nonneg_left (by omega : z.2-y.2≤s) ha
    exact ⟨by simpa only [mul_neg] using l,r⟩
  have hB : (-(b*s)≤b*(y.2-x.2)) ∧ b*(y.2-x.2)≤b*s := by
    have l := mul_le_mul_of_nonneg_left (by omega : -s≤y.2-x.2) hb
    have r := mul_le_mul_of_nonneg_left (by omega : y.2-x.2≤s) hb
    exact ⟨by simpa only [mul_neg] using l,r⟩
  have H : a*s+b*s≤s*s := by
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right hsum hs
  have he : triangle x y z = a*(z.2-y.2)-b*(y.2-x.2) := by
    dsimp [triangle,a,b]
    ring
  rw [he,abs_le]
  exact ⟨by linarith only [hA.1,hB.2,H],
    by linarith only [hA.2,hB.1,H]⟩

/-- All six orderings reduce to the same ordered bound, with area sign
changed by transposition. -/
theorem triangle_bound {s : ℤ} {x y z : Point}
    (hs : 0≤s) (hx : box s x) (hy : box s y) (hz : box s z) :
    |triangle x y z| ≤ s*s := by
  rcases le_total x.1 y.1 with hxy | hyx
  · rcases le_total y.1 z.1 with hyz | hzy
    · exact ordered_triangle hs hx hy hz hxy hyz
    · rcases le_total x.1 z.1 with hxz | hzx
      · rw [show triangle x y z = -triangle x z y by unfold triangle; ring,abs_neg]
        exact ordered_triangle hs hx hz hy hxz hzy
      · rw [show triangle x y z = triangle z x y by unfold triangle; ring]
        exact ordered_triangle hs hz hx hy hzx hxy
  · rcases le_total x.1 z.1 with hxz | hzx
    · rw [show triangle x y z = -triangle y x z by unfold triangle; ring,abs_neg]
      exact ordered_triangle hs hy hx hz hyx hxz
    · rcases le_total y.1 z.1 with hyz | hzy
      · rw [show triangle x y z = triangle y z x by unfold triangle; ring]
        exact ordered_triangle hs hy hz hx hyz hzx
      · rw [show triangle x y z = -triangle z y x by unfold triangle; ring,abs_neg]
        exact ordered_triangle hs hz hy hx hzy hyx

/-- Three points on a modular affine line cannot have a nonzero ordinary
integer determinant if the modulus exceeds their square width squared. -/
theorem modular_affine_collinear {d : ℕ} {s : ℤ} {x y z : Point}
    (hs : 0≤s) (hds : s*s<(d:ℤ))
    (hx : box s x) (hy : box s y) (hz : box s z)
    (a b : ZMod d)
    (h₁ : (x.2:ZMod d)=a*(x.1:ZMod d)+b)
    (h₂ : (y.2:ZMod d)=a*(y.1:ZMod d)+b)
    (h₃ : (z.2:ZMod d)=a*(z.1:ZMod d)+b) : triangle x y z=0 := by
  have hh : (triangle x y z : ZMod d)=0 := by
    simp only [triangle,Int.cast_sub,Int.cast_mul,h₁,h₂,h₃]
    ring
  have ha : |triangle x y z| < (d:ℤ) := (triangle_bound hs hx hy hz).trans_lt hds
  by_contra hn
  have hd :=
    Int.natAbs_le_of_dvd_ne_zero ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hh) hn
  rw [Int.natAbs_natCast] at hd
  rw [← Int.natCast_natAbs] at ha
  omega

#print axioms triangle_bound
#print axioms modular_affine_collinear

end DensePrime.QuadraticEnvelope
