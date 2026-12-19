import EightTripleZMod
namespace SunDistinctPowers.EightLocal

theorem triple_456_zmod {d : ℕ} (hd : 36 < d)
    (hw : ∀ i : Fin 3, Nat.Coprime (4+i.val) d) (x : Fin 3 → (ZMod d)ˣ) :
    ∃ s : Equiv.Perm (Fin 3), Function.Injective
      (fun i => ((4+i.val : ℕ) : ZMod d) * (x (s i) : ZMod d)) := by
  refine triple_zmod_no_wrap (fun i => 4+i.val) hw ?_ ?_ x
  · intro i j
    exact lt_of_le_of_lt (Nat.mul_le_mul (by have := i.isLt; omega)
      (by have := j.isLt; omega) : (4+i.val)*(4+j.val) ≤ 6*6) hd
  · intro i j k l
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> decide
#print axioms triple_456_zmod

theorem triple_567_zmod {d : ℕ} (hd : 49 < d)
    (hw : ∀ i : Fin 3, Nat.Coprime (5+i.val) d) (x : Fin 3 → (ZMod d)ˣ) :
    ∃ s : Equiv.Perm (Fin 3), Function.Injective
      (fun i => ((5+i.val : ℕ) : ZMod d) * (x (s i) : ZMod d)) := by
  refine triple_zmod_no_wrap (fun i => 5+i.val) hw ?_ ?_ x
  · intro i j
    exact lt_of_le_of_lt (Nat.mul_le_mul (by have := i.isLt; omega)
      (by have := j.isLt; omega) : (5+i.val)*(5+j.val) ≤ 7*7) hd
  · intro i j k l
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> decide
#print axioms triple_567_zmod

theorem triple_678_zmod {d : ℕ} (hd : 64 < d)
    (hw : ∀ i : Fin 3, Nat.Coprime (6+i.val) d) (x : Fin 3 → (ZMod d)ˣ) :
    ∃ s : Equiv.Perm (Fin 3), Function.Injective
      (fun i => ((6+i.val : ℕ) : ZMod d) * (x (s i) : ZMod d)) := by
  refine triple_zmod_no_wrap (fun i => 6+i.val) hw ?_ ?_ x
  · intro i j
    exact lt_of_le_of_lt (Nat.mul_le_mul (by have := i.isLt; omega)
      (by have := j.isLt; omega) : (6+i.val)*(6+j.val) ≤ 8*8) hd
  · intro i j k l
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> decide
#print axioms triple_678_zmod

end SunDistinctPowers.EightLocal
