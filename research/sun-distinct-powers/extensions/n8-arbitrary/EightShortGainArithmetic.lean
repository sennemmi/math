import Mathlib

namespace SunDistinctPowers.EightLocal

private theorem product_bounded_by_eight (a : List ℕ) (ha : ∀ x ∈ a, x ≤ 8) :
    a.prod ≤ 8^a.length := by
  induction a with
  | nil => simp
  | cons x xs ih =>
    simpa only [List.prod_cons,List.length_cons,pow_succ',Nat.succ_eq_add_one] using
      Nat.mul_le_mul (ha x (by simp)) (ih (by intro y hy; exact ha y (by simp [hy])))

/-- The arithmetic no-wrap endpoint for the finite mixed coverage.
Two short products of weights congruent modulo an admissible d≥32768
are equal as integers. This is not the graph-to-permutation bridge. -/
theorem short_gain_product_nowrap {d : ℕ} (hd : 32768 ≤ d) (hmin : 9 < d.minFac)
    (a b : List ℕ) (ha : a.length ≤ 5) (hb : b.length ≤ 5)
    (hA : ∀ x ∈ a, x ≤ 8) (hB : ∀ x ∈ b, x ≤ 8)
    (he : (a.prod : ZMod d) = (b.prod : ZMod d)) : a.prod = b.prod := by
  have hdn : d ≠ 32768 := by
    intro he
    subst d
    exact (by decide : ¬ 9 < Nat.minFac 32768) hmin
  have hdt : 8^5 < d := by norm_num; omega
  have hax : a.prod < d := (product_bounded_by_eight a hA).trans_lt
    ((Nat.pow_le_pow_right (by decide : 0 < 8) ha).trans_lt hdt)
  have hbx : b.prod < d := (product_bounded_by_eight b hB).trans_lt
    ((Nat.pow_le_pow_right (by decide : 0 < 8) hb).trans_lt hdt)
  simpa only [ZMod.val_natCast_of_lt hax,ZMod.val_natCast_of_lt hbx] using congrArg ZMod.val he

#print axioms short_gain_product_nowrap
end SunDistinctPowers.EightLocal
