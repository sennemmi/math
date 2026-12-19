import Mathlib.Data.Finset.Max
import Mathlib.Data.Int.Interval
import Mathlib.Algebra.Ring.Units
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Lean.Elab.Tactic.Omega

/-! Primitive integer directions: cancel the step and direction modulo the
modulus, recover the integral line parameter by Bézout, and count points. -/

namespace DensePrime.PrimitiveLine

theorem slopes_eq {R : Type*} [CommRing R] {a b d e : ℤ} {z w : R}
    (ha : IsUnit (a : R)) (hd : IsUnit (d : R)) (he : IsUnit (e : R))
    (hz : z * ((d : R) * a) = (d : R) * b)
    (hw : w * ((e : R) * a) = (e : R) * b) : z = w := by
  have hz' : (d : R) * (z * a) = (d : R) * b := by
    rw [← hz]
    ring
  have hw' : (e : R) * (w * a) = (e : R) * b := by
    rw [← hw]
    ring
  have hab : z * (a : R) = w * a :=
    (hd.mul_left_cancel hz').trans (he.mul_left_cancel hw').symm
  exact ha.mul_right_cancel hab

theorem direction_parameter {a b u v dx dy : ℤ}
    (hbez : u*a+v*b=1) (hdet : a*dy=b*dx) :
    dx = (u*dx+v*dy)*a ∧ dy = (u*dx+v*dy)*b := by
  constructor
  · calc
      dx = (u*a+v*b)*dx := by rw [hbez, one_mul]
      _ = u*a*dx+v*(b*dx) := by ring
      _ = (u*dx+v*dy)*a := by rw [← hdet]; ring
  · calc
      dy = (u*a+v*b)*dy := by rw [hbez, one_mul]
      _ = u*(a*dy)+v*b*dy := by ring
      _ = (u*dx+v*dy)*b := by rw [hdet]; ring

theorem card_line {P : Finset (ℤ × ℤ)} {o : ℤ × ℤ} {s a b u v : ℤ}
    (hs : 0 ≤ s) (hbez : u*a+v*b=1)
    (hbox : ∀ p ∈ P, 0 ≤ p.1 ∧ p.1 ≤ s ∧ 0 ≤ p.2 ∧ p.2 ≤ s)
    (hline : ∀ p ∈ P, a*(p.2-o.2)=b*(p.1-o.1)) :
    ((P.card : ℤ)-1)*max |a| |b| ≤ s := by
  classical
  let t (p : ℤ × ℤ) := u*(p.1-o.1)+v*(p.2-o.2)
  have ht (p) (hp : p ∈ P) :
      p.1-o.1 = t p*a ∧ p.2-o.2 = t p*b :=
    direction_parameter hbez (hline p hp)
  let T := P.image t
  have hcard : T.card = P.card := by
    apply Finset.card_image_iff.mpr
    intro p hp q hq h
    obtain ⟨hp₁,hp₂⟩ := ht p hp
    obtain ⟨hq₁,hq₂⟩ := ht q hq
    rw [h] at hp₁ hp₂
    exact Prod.ext (by omega) (by omega)
  by_cases h : P.Nonempty
  · have hT : T.Nonempty := h.image t
    let l := T.min' hT
    let r := T.max' hT
    have hl : l ∈ T := T.min'_mem hT
    have hr : r ∈ T := T.max'_mem hT
    have hlr : l ≤ r := T.min'_le _ hr
    have hsub : T ⊆ Finset.Icc l r := by
      intro x hx
      exact Finset.mem_Icc.mpr ⟨T.min'_le x hx,T.le_max' x hx⟩
    have hN := Finset.card_le_card hsub
    rw [hcard, Int.card_Icc] at hN
    have hwidth : (P.card : ℤ)-1 ≤ r-l := by omega
    obtain ⟨p,hp,hpl⟩ := Finset.mem_image.mp hl
    obtain ⟨q,hq,hqr⟩ := Finset.mem_image.mp hr
    have ha : (r-l)*a = q.1-p.1 := by
      rw [← hpl, ← hqr, sub_mul, ← (ht p hp).1, ← (ht q hq).1]
      ring
    have hb : (r-l)*b = q.2-p.2 := by
      rw [← hpl, ← hqr, sub_mul, ← (ht p hp).2, ← (ht q hq).2]
      ring
    obtain ⟨hp₁,hp₂,hp₃,hp₄⟩ := hbox p hp
    obtain ⟨hq₁,hq₂,hq₃,hq₄⟩ := hbox q hq
    have hsa : (r-l)*|a| ≤ s := by
      by_cases hsign : 0 ≤ a
      · rw [abs_of_nonneg hsign, ha]; omega
      · rw [abs_of_nonpos (by omega : a ≤ 0), mul_neg, ha]; omega
    have hsb : (r-l)*|b| ≤ s := by
      by_cases hsign : 0 ≤ b
      · rw [abs_of_nonneg hsign, hb]; omega
      · rw [abs_of_nonpos (by omega : b ≤ 0), mul_neg, hb]; omega
    rcases le_total |a| |b| with hab | hba
    · rw [max_eq_right hab]
      exact (mul_le_mul_of_nonneg_right hwidth (abs_nonneg b)).trans hsb
    · rw [max_eq_left hba]
      exact (mul_le_mul_of_nonneg_right hwidth (abs_nonneg a)).trans hsa
  · rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.card_empty]
    have hmax : 0 ≤ max |a| |b| := (abs_nonneg a).trans (le_max_left _ _)
    simp only [Nat.cast_zero, zero_sub, neg_mul, one_mul]
    omega

#print axioms slopes_eq
#print axioms direction_parameter
#print axioms card_line

end DensePrime.PrimitiveLine
