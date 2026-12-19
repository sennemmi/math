import EightTripleUnits

namespace SunDistinctPowers.EightLocal

/-- A nonwrapping three-weight table with distinct directed rational
quotients gives matching for units modulo d. -/
theorem triple_zmod_no_wrap {d : ℕ} (w : Fin 3 → ℕ)
    (hw : ∀ i, Nat.Coprime (w i) d)
    (hbound : ∀ i j, w i * w j < d)
    (hratio : ∀ {i j k l : Fin 3}, i ≠ j → k ≠ l →
      w j * w k = w l * w i → i = k ∧ j = l)
    (x : Fin 3 → (ZMod d)ˣ) :
    ∃ s : Equiv.Perm (Fin 3), Function.Injective
      (fun i => (w i : ZMod d) * (x (s i) : ZMod d)) := by
  let W (i : Fin 3) := ZMod.unitOfCoprime (w i) (hw i)
  have hu (i : Fin 3) : (W i : ZMod d) = (w i : ZMod d) :=
    ZMod.coe_unitOfCoprime _ _
  have huniq {i j k l : Fin 3} (hij : i ≠ j) (hkl : k ≠ l)
      (hh : W j / W i = W l / W k) : i = k ∧ j = l := by
    have hh' := congrArg (fun a : (ZMod d)ˣ => (a : ZMod d)) ((div_eq_div_iff_mul_eq_mul).1 hh)
    simp only [Units.val_mul, hu] at hh'
    simp only [← Nat.cast_mul] at hh'
    have hval := congrArg ZMod.val hh'
    apply hratio hij hkl
    simpa only [ZMod.val_natCast_of_lt (hbound j k), ZMod.val_natCast_of_lt (hbound l i)]
      using hval
  obtain ⟨s,hs⟩ := triple_units_of_unique_ratios W x huniq
  exact ⟨s, by simpa only [hu] using hs⟩

theorem triple_123_zmod {d : ℕ} (hd : 9 < d)
    (hw : ∀ i : Fin 3, Nat.Coprime (i.val+1) d) (x : Fin 3 → (ZMod d)ˣ) :
    ∃ s : Equiv.Perm (Fin 3), Function.Injective
      (fun i => ((i.val+1 : ℕ) : ZMod d) * (x (s i) : ZMod d)) := by
  refine triple_zmod_no_wrap (fun i => i.val+1) hw ?_ ?_ x
  · intro i j
    exact lt_of_le_of_lt (Nat.mul_le_mul (by have := i.isLt; omega)
      (by have := j.isLt; omega) : (i.val+1)*(j.val+1) ≤ 3*3) hd
  · intro i j k l
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> decide

#print axioms triple_zmod_no_wrap
#print axioms triple_123_zmod
end SunDistinctPowers.EightLocal
