import DensePrimeTwoHoleTransport
import Mathlib.Data.Nat.Prime.Basic

/-! Simultaneous scaling of equal actual unit holes in the even-half-order
case. The two canonical matchings are inputs from the scaffold construction. -/

namespace DensePrime.EvenUnitScaling

open DensePrime.TwoHoleTransport

private theorem coprime_four {a : Nat} (ha : a % 2 = 1) : a.Coprime 4 := by
  have h : a.Coprime 2 := Nat.coprime_two_right.mpr ⟨a/2, by omega⟩
  change a.Coprime (2*2)
  exact Nat.coprime_mul_iff_right.mpr ⟨h,h⟩

theorem canonical_even_coprime {s : Nat} (hs : s % 2 = 0) :
    (s+1).Coprime (4*s) := by
  apply Nat.coprime_mul_iff_right.mpr
  refine ⟨coprime_four (by omega), ?_⟩
  rw [Nat.add_comm s 1]
  exact Nat.coprime_add_self_left.mpr (by simp)

theorem canonical_odd_coprime {s : Nat} (hs : s % 2 = 1) :
    (s+2).Coprime (4*s) := by
  have h₂ : (2 : Nat).Coprime s :=
    (Nat.coprime_two_right.mpr ⟨s/2, by omega⟩ : s.Coprime 2).symm
  apply Nat.coprime_mul_iff_right.mpr
  refine ⟨coprime_four (by omega), ?_⟩
  rw [Nat.add_comm s 2]
  exact Nat.coprime_add_self_left.mpr h₂

private def stretch {n : Nat} (u : (ZMod n)ˣ) : ZMod n ≃ ZMod n where
  toFun x := x * (u : ZMod n)
  invFun x := x * (↑u⁻¹ : ZMod n)
  left_inv x := by simp [mul_assoc]
  right_inv x := by simp [mul_assoc]

/-- Moving any one equal unit gap to any other preserves the matching. -/
theorem scale_equal_unit {n c a : Nat} (hc : c.Coprime n) (ha : a.Coprime n)
    (h : Matching (·+·) (0 : ZMod n) (c : ZMod n) 0 (c : ZMod n)) :
    Matching (·+·) (0 : ZMod n) (a : ZMod n) 0 (a : ZMod n) := by
  let v := ZMod.unitOfCoprime c hc
  let w := ZMod.unitOfCoprime a ha
  let E := stretch (v⁻¹*w)
  have hAdd (x y : ZMod n) : E (x+y) = E x + E y := by
    change (x+y)*((↑(v⁻¹*w) : ZMod n)) =
      x*((↑(v⁻¹*w) : ZMod n))+y*((↑(v⁻¹*w) : ZMod n))
    exact add_mul _ _ _
  have hz : E 0 = 0 := by simp [E,stretch]
  have hc' : E (c : ZMod n) = (a : ZMod n) := by
    change (↑v : ZMod n) * (↑(v⁻¹*w) : ZMod n) = (↑w : ZMod n)
    simp [← mul_assoc]
  simpa only [hz,hc'] using transport E E E E.injective hAdd h

/-- An actual gap projected to a unit modulo the even half-order is already
a unit modulo the full order. -/
theorem projected_coprime {s a : Nat} (ha : a.Coprime (2*s)) :
    a.Coprime (4*s) := by
  obtain ⟨h₂,hs⟩ := Nat.coprime_mul_iff_right.mp ha
  have h₄ : a.Coprime 4 := by
    change a.Coprime (2*2)
    exact Nat.coprime_mul_iff_right.mpr ⟨h₂,h₂⟩
  exact Nat.coprime_mul_iff_right.mpr ⟨h₄,hs⟩

/-- Only the two normalized scaffold switches are left as explicit inputs. -/
theorem equal_actual {s a : Nat} (ha : a.Coprime (2*s))
    (he : s % 2 = 0 → Matching (·+·) (0 : ZMod (4*s))
      ((s+1 : Nat) : ZMod (4*s)) 0 ((s+1 : Nat) : ZMod (4*s)))
    (ho : s % 2 = 1 → Matching (·+·) (0 : ZMod (4*s))
      ((s+2 : Nat) : ZMod (4*s)) 0 ((s+2 : Nat) : ZMod (4*s))) :
    Matching (·+·) (0 : ZMod (4*s)) (a : ZMod (4*s)) 0 (a : ZMod (4*s)) := by
  by_cases hs : s % 2 = 0
  · exact scale_equal_unit (canonical_even_coprime hs) (projected_coprime ha) (he hs)
  · have hs' : s % 2 = 1 := by omega
    exact scale_equal_unit (canonical_odd_coprime hs') (projected_coprime ha) (ho hs')

#print axioms canonical_even_coprime
#print axioms canonical_odd_coprime
#print axioms equal_actual

end DensePrime.EvenUnitScaling
