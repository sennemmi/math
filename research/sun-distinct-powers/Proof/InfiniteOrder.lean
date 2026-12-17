import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic

namespace SunDistinctPowers
section InfiniteOrder
variable {G : Type*} [Group G]

/-- Commensurability transitivity uses multiplication of exponents, not
commutativity of the ambient group. -/
theorem common_zpow_trans {a b c : G} {u v s t : ℤ}
    (hu : u ≠ 0) (hv : v ≠ 0) (hs : s ≠ 0) (ht : t ≠ 0)
    (hab : a^u=b^v) (hbc : b^s=c^t) :
    ∃ i j : ℤ, i ≠ 0 ∧ j ≠ 0 ∧ a^i=c^j := by
  refine ⟨u*s,t*v,mul_ne_zero hu hs,mul_ne_zero ht hv,?_⟩
  calc
    a^(u*s) = (a^u)^s := zpow_mul a u s
    _ = (b^v)^s := by rw [hab]
    _ = (b^s)^v := by rw [← zpow_mul, ← zpow_mul, mul_comm v s]
    _ = c^(t*v) := by rw [hbc, zpow_mul]

/-- If the integer-power map of the base is injective, a collision of
outputs implies equality of the cross-multiplied slopes. -/
theorem slope_cross_of_collision {a b x : G} {i j ua va ub vb : ℤ}
    (hx : Function.Injective (fun z : ℤ => x^z))
    (ha : a^va=x^ua) (hb : b^vb=x^ub) (hab : a^i=b^j) :
    i*ua*vb = j*ub*va := by
  apply hx
  calc
    x^(i*ua*vb) = (x^ua)^(i*vb) := by rw [← zpow_mul]; congr 1; ac_rfl
    _ = (a^va)^(i*vb) := by rw [ha]
    _ = (a^i)^(va*vb) := by rw [← zpow_mul, ← zpow_mul]; congr 1; ac_rfl
    _ = (b^j)^(va*vb) := by rw [hab]
    _ = (b^vb)^(j*va) := by rw [← zpow_mul, ← zpow_mul]; congr 1; ac_rfl
    _ = x^(j*ub*va) := by rw [hb, ← zpow_mul]; congr 1; ac_rfl

#print axioms common_zpow_trans
#print axioms slope_cross_of_collision
end InfiniteOrder
end SunDistinctPowers

namespace SunDistinctPowers
section InfiniteOrder
variable {G : Type*} [Group G]

theorem zpow_injective_of_order_zero {x : G} (h0 : orderOf x = 0) :
    Function.Injective (fun z : ℤ => x^z) := by
  intro a b h
  have hdiv := (orderOf_dvd_sub_iff_zpow_eq_zpow (x := x)).mpr h
  rwa [h0, Nat.cast_zero, zero_dvd_iff, sub_eq_zero] at hdiv

theorem slope_unique {x a : G} {u v s t : ℤ} (h0 : orderOf x = 0)
    (hv : v ≠ 0) (ht : t ≠ 0) (h₁ : a^v=x^u) (h₂ : a^t=x^s) :
    (u : ℚ)/(v : ℚ) = (s : ℚ)/(t : ℚ) := by
  have he := slope_cross_of_collision (zpow_injective_of_order_zero h0)
    h₁ h₂ (rfl : a^(1:ℤ) = a^(1:ℤ))
  simp only [one_mul] at he
  apply (div_eq_div_iff (by exact_mod_cast hv) (by exact_mod_cast ht)).2
  exact_mod_cast he

#print axioms zpow_injective_of_order_zero
#print axioms slope_unique
end InfiniteOrder
end SunDistinctPowers
