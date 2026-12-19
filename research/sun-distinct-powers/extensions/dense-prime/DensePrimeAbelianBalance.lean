import Mathlib

open scoped BigOperators

namespace DensePrime.AbelianBalance

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

private theorem choose_outside (B : Finset G) (hc : B.card < Fintype.card G) :
    ∃ x : G, x ∉ B := by
  classical
  by_contra! h
  have hs : (Finset.univ : Finset G) ⊆ B := fun x _ => h x
  have hn := Finset.card_le_card hs
  rw [Finset.card_univ] at hn
  omega

private theorem image_card_le (Q : Finset G) (f : G → G) :
    (Q.image f).card ≤ Q.card := Finset.card_image_le

/-- Translating a doubling fiber by b gives a disjoint set of equal size. -/
theorem doubling_fiber_half (d b : G) (hb : b + b ≠ 0) :
    2 * ((Finset.univ : Finset G).filter fun x => x + x = d).card ≤ Fintype.card G := by
  classical
  let S := (Finset.univ : Finset G).filter fun x => x + x = d
  let T := S.image fun x => x + b
  have hT : T.card = S.card := by
    apply Finset.card_image_of_injective
    intro x y h
    exact add_right_cancel h
  have hd : Disjoint S T := by
    refine Finset.disjoint_left.mpr ?_
    intro z hzS hzT
    obtain ⟨x,hx,hxz⟩ := Finset.mem_image.mp hzT
    have hx' : x + x = d := (Finset.mem_filter.mp hx).2
    have hz' : z + z = d := (Finset.mem_filter.mp hzS).2
    apply hb
    apply add_left_cancel (a := d)
    calc
      d + (b + b) = (x + b) + (x + b) := by rw [← hx']; abel
      _ = d := by rw [hxz, hz']
      _ = d + 0 := by simp
  have hcap := Finset.card_le_univ (S ∪ T)
  rw [Finset.card_union_of_disjoint hd, hT] at hcap
  change 2 * S.card ≤ Fintype.card G
  omega

/-- Four translated forbidden sets suffice: choose x for both candidate pairs,
then the two possible doubled sums cannot both equal d. -/
theorem pair_extension (Q : Finset G) (d b : G) (hb : b + b ≠ 0)
    (hsize : 4 * Q.card < Fintype.card G) :
    ∃ x y : G, x ∉ Q ∧ y ∉ Q ∧ x ≠ y ∧ x + y = d := by
  classical
  let S := Q.image fun x => d - x
  let T := Q.image fun x => x - b
  let U := Q.image fun x => d - x - b
  let B := Q ∪ S ∪ T ∪ U
  have h₁ := Finset.card_union_le Q S
  have h₂ := Finset.card_union_le (Q ∪ S) T
  have h₃ := Finset.card_union_le (Q ∪ S ∪ T) U
  have hs : S.card ≤ Q.card := image_card_le _ _
  have ht : T.card ≤ Q.card := image_card_le _ _
  have hu : U.card ≤ Q.card := image_card_le _ _
  have hB : B.card < Fintype.card G := by dsimp [B]; omega
  obtain ⟨x,hx⟩ := choose_outside B hB
  have hxQ : x ∉ Q := fun h => hx (by simp [B,h])
  have hyQ : d - x ∉ Q := by
    intro h
    have hm : x ∈ S := Finset.mem_image.mpr ⟨d-x,h,by abel⟩
    exact hx (by simp [B,hm])
  have hxBQ : x + b ∉ Q := by
    intro h
    have hm : x ∈ T := Finset.mem_image.mpr ⟨x+b,h,by abel⟩
    exact hx (by simp [B,hm])
  have hyBQ : d - (x + b) ∉ Q := by
    intro h
    have hm : x ∈ U := Finset.mem_image.mpr ⟨d-(x+b),h,by abel⟩
    exact hx (by simp [B,hm])
  by_cases h : x = d - x
  · have hne : x + b ≠ d - (x + b) := by
      intro he
      have h₀ : x + x = d := calc
        x + x = x + (d - x) := congrArg (fun z => x + z) h
        _ = d := by abel
      have h₁' : (x + b) + (x + b) = d := calc
        (x + b) + (x + b) = (x + b) + (d - (x + b)) :=
          congrArg (fun z => (x + b) + z) he
        _ = d := by abel
      apply hb
      apply add_left_cancel (a := d)
      calc
        d + (b + b) = (x + b) + (x + b) := by rw [← h₀]; abel
        _ = d + 0 := by simp [h₁']
    exact ⟨x+b,d-(x+b),hxBQ,hyBQ,hne,by abel⟩
  · exact ⟨x,d-x,hxQ,hyQ,h,by abel⟩

/-- In exponent two, nonzero target sum is precisely the two-hole condition. -/
theorem distinct_pair_sum_iff (h₂ : ∀ x : G, x + x = 0) (d : G) :
    (∃ x y : G, x ≠ y ∧ x + y = d) ↔ d ≠ 0 := by
  constructor
  · rintro ⟨x,y,hxy,hs⟩ hd
    apply hxy
    apply add_left_cancel (a := x)
    rw [h₂, hs, hd]
  · intro hd
    exact ⟨0,d,Ne.symm hd,zero_add d⟩

/-- The three-point extension costs only two translated copies of Q and two singleton
exclusions, once the first point is fixed. -/
theorem triple_extension (Q : Finset G) (d : G) (h₂ : ∀ x : G, x + x = 0)
    (hsize : 2 * Q.card + 2 < Fintype.card G) :
    ∃ x y z : G, x ∉ Q ∧ y ∉ Q ∧ z ∉ Q ∧
      x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ x + y + z = d := by
  classical
  have hdQ : (insert d Q).card < Fintype.card G := by
    have h := Finset.card_insert_le d Q
    omega
  obtain ⟨x,hx⟩ := choose_outside (insert d Q) hdQ
  have hxd : x ≠ d := fun h => hx (by simp [h])
  have hxQ : x ∉ Q := fun h => hx (by simp [h])
  let S := Q.image fun z => d - x - z
  let B := insert d (insert x (Q ∪ S))
  have hs : S.card ≤ Q.card := image_card_le _ _
  have hc := Finset.card_union_le Q S
  have ha := Finset.card_insert_le x (Q ∪ S)
  have hb := Finset.card_insert_le d (insert x (Q ∪ S))
  have hB : B.card < Fintype.card G := by dsimp [B]; omega
  obtain ⟨y,hy⟩ := choose_outside B hB
  have hyd : y ≠ d := fun h => hy (by simp [B,h])
  have hyx : y ≠ x := fun h => hy (by simp [B,h])
  have hyQ : y ∉ Q := fun h => hy (by simp [B,h])
  let z := d - x - y
  have hzQ : z ∉ Q := by
    intro h
    have hm : y ∈ S := Finset.mem_image.mpr ⟨z,h,by dsimp [z]; abel⟩
    exact hy (by simp [B,hm])
  have hsum : x + y + z = d := by dsimp [z]; abel
  have hxz : x ≠ z := by
    intro he
    apply hyd
    calc
      y = y + (x+x) := by simp [h₂]
      _ = x + y + z := by rw [← he]; abel
      _ = d := hsum
  have hyz : y ≠ z := by
    intro he
    apply hxd
    calc
      x = x + (y+y) := by simp [h₂]
      _ = x + y + z := by rw [← he]; abel
      _ = d := hsum
  exact ⟨x,y,z,hxQ,hyQ,hzQ,Ne.symm hyx,hxz,hyz,hsum⟩


/-- With the base sample fixed, prescribe the sum of its two-element extension. -/
theorem pair_finset_balance (Q : Finset G) (total b : G) (hb : b + b ≠ 0)
    (hsize : 4 * Q.card < Fintype.card G) :
    ∃ Z : Finset G, Q ⊆ Z ∧ Z.card = Q.card + 2 ∧ (∑ z ∈ Z, z) = total := by
  obtain ⟨x,y,hx,hy,hxy,hs⟩ := pair_extension Q (total - ∑ q ∈ Q, q) b hb hsize
  have hx' : x ∉ insert y Q := by simp [hxy,hx]
  refine ⟨insert x (insert y Q), ?_, ?_, ?_⟩
  · intro z hz
    simp [hz]
  · simp only [Finset.card_insert_of_notMem hx', Finset.card_insert_of_notMem hy]
  · rw [Finset.sum_insert hx', Finset.sum_insert hy, ← add_assoc, hs]
    abel

/-- The analogous construction in exponent two adds exactly three points. -/
theorem triple_finset_balance (Q : Finset G) (total : G)
    (h₂ : ∀ x : G, x + x = 0) (hsize : 2 * Q.card + 2 < Fintype.card G) :
    ∃ Z : Finset G, Q ⊆ Z ∧ Z.card = Q.card + 3 ∧ (∑ z ∈ Z, z) = total := by
  obtain ⟨x,y,z,hx,hy,hz,hxy,hxz,hyz,hs⟩ :=
    triple_extension Q (total - ∑ q ∈ Q, q) h₂ hsize
  have hx' : x ∉ insert y (insert z Q) := by simp [hxy,hxz,hx]
  have hy' : y ∉ insert z Q := by simp [hyz,hy]
  refine ⟨insert x (insert y (insert z Q)), ?_, ?_, ?_⟩
  · intro w hw
    simp [hw]
  · simp only [Finset.card_insert_of_notMem hx', Finset.card_insert_of_notMem hy',
      Finset.card_insert_of_notMem hz]
  · rw [Finset.sum_insert hx', Finset.sum_insert hy', Finset.sum_insert hz,
      ← add_assoc, ← add_assoc, hs]
    abel

-- The source of the low-bias base sample is not a theorem in this module.
#print axioms doubling_fiber_half
#print axioms pair_extension
#print axioms distinct_pair_sum_iff
#print axioms triple_extension
#print axioms pair_finset_balance
#print axioms triple_finset_balance

end DensePrime.AbelianBalance
