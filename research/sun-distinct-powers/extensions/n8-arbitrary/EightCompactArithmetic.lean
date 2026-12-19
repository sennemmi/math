import EightCompactSeedChecker

namespace SunDistinctPowers.EightLocal.SeedChecker

theorem inverse_spec {d a : ℕ} (hd : 1 < d) (ha : Nat.Coprime a d) :
    inverse d a < d ∧ a * inverse d a % d = 1 := by
  letI : NeZero d := ⟨by omega⟩
  let u := ZMod.unitOfCoprime a ha
  let r := ((u⁻¹ : (ZMod d)ˣ) : ZMod d).val
  have hrv := ZMod.val_lt ((u⁻¹ : (ZMod d)ˣ) : ZMod d)
  have hm : (a : ZMod d) * (r : ZMod d) = 1 := by
    have hu : (u : ZMod d) = (a : ZMod d) := ZMod.coe_unitOfCoprime a ha
    rw [← hu,ZMod.natCast_zmod_val, ← Units.val_mul]
    simp
  have hmod : a*r % d = 1 := by
    have hh : a*r % d = 1 % d := (ZMod.natCast_eq_natCast_iff _ _ _).mp
      (show ((a*r : ℕ) : ZMod d) = (1 : ℕ) by simpa [Nat.cast_mul] using hm)
    exact hh.trans (Nat.mod_eq_of_lt hd)
  unfold inverse
  cases he : (List.range d).find? (fun r => decide (a*r%d=1)) with
  | none =>
    have hh := (List.find?_eq_none.mp he) r (List.mem_range.mpr hrv)
    exact (hh (decide_eq_true hmod)).elim
  | some k =>
    change k < d ∧ a*k % d = 1
    have hk : decide (a*k % d = 1) = true := List.find?_some (p := fun r => decide (a*r % d = 1)) he
    exact ⟨List.mem_range.mp (List.mem_of_find?_eq_some he),of_decide_eq_true hk⟩

/-- The executable inverse agrees with the inverse unit used in the
symbolic collision graph. -/
theorem cast_inverse {d a : ℕ} (hd : 1 < d) (ha : Nat.Coprime a d) :
    (inverse d a : ZMod d) =
      (((ZMod.unitOfCoprime a ha)⁻¹ : (ZMod d)ˣ) : ZMod d) := by
  let u := ZMod.unitOfCoprime a ha
  have h := (inverse_spec hd ha).2
  have hu : (u : ZMod d) * (inverse d a : ZMod d) = 1 := by
    rw [ZMod.coe_unitOfCoprime, ← Nat.cast_mul]
    have hh : a * inverse d a ≡ 1 [MOD d] :=
      h.trans (Nat.mod_eq_of_lt hd).symm
    simpa only [Nat.cast_one] using (ZMod.natCast_eq_natCast_iff _ _ _).mpr hh
  calc
    (inverse d a : ZMod d) = (u⁻¹ : (ZMod d)ˣ) * ((u : ZMod d) * (inverse d a : ZMod d)) := by
      rw [← mul_assoc, ← Units.val_mul]
      simp
    _ = _ := by rw [hu,mul_one]

theorem mulMod_realizes {d a b : ℕ} {u v : ZMod d}
    (hd : 0 < d) (ha : a = u.val) (hb : b = v.val) :
    mulMod d a b = (u*v).val := by simp [mulMod,ha,hb,ZMod.val_mul]

#print axioms inverse_spec
#print axioms cast_inverse
end SunDistinctPowers.EightLocal.SeedChecker
