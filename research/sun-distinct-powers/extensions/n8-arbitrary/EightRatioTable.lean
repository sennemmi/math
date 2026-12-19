import EightCollisionScore

namespace SunDistinctPowers.EightLocal

/-- Number of ordered row pairs carrying a specified positive rational
ratio, using exact integer cross multiplication. -/
def rationalRowFibre (m : ℕ) (i j : Fin m) : Finset (Fin m × Fin m) :=
  Finset.univ.filter fun kl =>
    kl.1 ≠ kl.2 ∧ (kl.1.val+1)*(j.val+1) = (i.val+1)*(kl.2.val+1)

def doublingRows {m : ℕ} (i j : Fin m) : Prop :=
  i.val+1 = 2*(j.val+1) ∨ j.val+1 = 2*(i.val+1)

instance {m : ℕ} (i j : Fin m) : Decidable (doublingRows i j) := by
  unfold doublingRows
  infer_instance

set_option maxRecDepth 20000 in
private theorem rows6 : ∀ i j : Fin 6, i ≠ j →
    (rationalRowFibre 6 i j).card ≤ 2 + (if doublingRows i j then 1 else 0) := by decide

set_option maxRecDepth 20000 in
private theorem rows7 : ∀ i j : Fin 7, i ≠ j →
    (rationalRowFibre 7 i j).card ≤ 2 + (if doublingRows i j then 1 else 0) := by decide

set_option maxRecDepth 20000 in
private theorem rows8 : ∀ i j : Fin 8, i ≠ j →
    (rationalRowFibre 8 i j).card ≤ 2 + (if doublingRows i j then 2 else 0) := by decide

theorem rationalRowFibre_le {m : ℕ} (hm : 6 ≤ m) (hm8 : m ≤ 8)
    (i j : Fin m) (h : i ≠ j) :
    (rationalRowFibre m i j).card ≤
      2 + (if doublingRows i j then (if m = 8 then 2 else 1) else 0) := by
  interval_cases m
  · simpa using rows6 i j h
  · simpa using rows7 i j h
  · simpa using rows8 i j h

#print axioms rationalRowFibre_le
end SunDistinctPowers.EightLocal
