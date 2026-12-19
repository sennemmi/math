import AsymptoticSun

namespace SunDistinctPowers.EightLocal

/-- Pair weights need not be consecutive or sum to at most nine:
only their nonzero squared difference matters. -/
theorem pair_of_square_difference {G : Type*} [Group G] (x y : G) {i j : ℕ}
    (hij : i < j) (hnd : ¬ orderOf x ∣ j*j-i*i) :
    x^i ≠ y^j ∨ y^i ≠ x^j := by
  by_cases hxy : x^i = y^j
  · right
    intro hyx
    have hsq := two_orientation_square_collision hxy hyx
    have hle : i*i ≤ j*j := Nat.mul_le_mul hij.le hij.le
    have hz : x^(j*j-i*i)=1 := by
      apply mul_left_cancel (a:=x^(i*i))
      rw [mul_one,←pow_add,Nat.add_comm (i*i),Nat.sub_add_cancel hle,← hsq]
    exact hnd (orderOf_dvd_of_pow_eq_one hz)
  · exact Or.inl hxy

/-- Coprimality of the squared difference certifies the two-slot match. -/
theorem pair_of_coprime_square_difference {G : Type*} [Group G] (x y : G)
    {i j : ℕ} (hx : 1 < orderOf x) (hij : i < j)
    (hc : Nat.Coprime (j*j-i*i) (orderOf x)) :
    x^i ≠ y^j ∨ y^i ≠ x^j := by
  apply pair_of_square_difference x y hij
  intro h
  have hh := Nat.gcd_eq_right h

  have h1 := hc.gcd_eq_one
  omega

#print axioms pair_of_square_difference
#print axioms pair_of_coprime_square_difference
end SunDistinctPowers.EightLocal
