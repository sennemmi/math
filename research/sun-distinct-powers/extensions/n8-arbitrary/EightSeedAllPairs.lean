import EightSeedPairSound

namespace SunDistinctPowers.EightLocal.SeedChecker

theorem rowFibreListScore_eq_pairScore_all {m d : ℕ} (hd : 1 < d)
    (hm : m < d.minFac) (x : Fin m → (ZMod d)ˣ) (a b : Fin m) :
    rowFibreListScore m d (x a : ZMod d).val (x b : ZMod d).val =
        pairScore (residueCell x) a b := by
  by_cases hab : a = b
  · subst b
    simp only [pairScore,if_pos rfl,rowFibreListScore]
    letI : NeZero d := ⟨by omega⟩
    let v := (x a : ZMod d).val
    have hmd : m < d := lt_of_lt_of_le hm (Nat.minFac_le (by omega))
    have hz (i : ℕ) (hi : i ∈ List.range m) :
        ((List.range m).filter fun j => j ≠ i ∧ ((i+1)*v)%d=((j+1)*v)%d).length = 0 := by
      apply List.length_eq_zero_iff.mpr
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro j hj
      obtain ⟨hj',he⟩ := List.mem_filter.mp hj
      have hh := of_decide_eq_true he
      have hi' := List.mem_range.mp hi
      have hj' := List.mem_range.mp hj'
      have ho : ((i+1 : ℕ) : ZMod d) * (x a : ZMod d) =
          ((j+1 : ℕ) : ZMod d) * (x a : ZMod d) := by
        have he := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hh.2
        simpa only [Nat.cast_mul,v,ZMod.natCast_zmod_val] using he
      have ho' := congrArg (fun z : ZMod d => z * (((x a)⁻¹ : (ZMod d)ˣ) : ZMod d)) ho
      have hcast : ((i+1 : ℕ) : ZMod d) = ((j+1 : ℕ) : ZMod d) := by
        simpa [mul_assoc,← Units.val_mul] using ho'
      have hnat := (ZMod.natCast_eq_natCast_iff _ _ _).mp hcast
      change (i+1)%d=(j+1)%d at hnat
      rw [Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at hnat
      exact hh.1 (by omega)
    change ((List.range m).map fun i =>
      ((List.range m).filter fun j => j ≠ i ∧ ((i+1)*v)%d=((j+1)*v)%d).length).sum = 0
    rw [List.map_congr_left hz]
    simp
  · exact rowFibreListScore_eq_pairScore hd x hab

#print axioms rowFibreListScore_eq_pairScore_all
end SunDistinctPowers.EightLocal.SeedChecker