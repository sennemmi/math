import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Prime.Basic
import Lean.Elab.Tactic.Omega

/-! The natural least-prime-factor restriction is a consequence of the
interval-of-units assumption; it is not an independent external hypothesis. -/
namespace DensePrime.IntervalUnits

theorem width_lt_minFac {k d : ℕ} (hd : 1 < d) (r : ZMod d)
    (hu : ∀ i : Fin k, IsUnit (r + (i.val : ZMod d))) : k < d.minFac := by
  by_contra! h
  let p := d.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  letI : Fact p.Prime := ⟨hp⟩
  let f : ZMod d →+* ZMod p := ZMod.castHom (Nat.minFac_dvd d) (ZMod p)
  let t : ZMod p := -(f r)
  let i : Fin k := ⟨t.val, (ZMod.val_lt t).trans_le h⟩
  have H : IsUnit (f (r + (i.val : ZMod d))) := (hu i).map f
  apply H.ne_zero
  rw [map_add, map_natCast]
  change f r + (t.val : ZMod p) = 0
  rw [ZMod.natCast_zmod_val]
  exact add_neg_cancel _

theorem offset_width_lt_minFac {k d : ℕ} (hd : 1 < d) (r : ZMod d)
    (hu : ∀ i : Fin k, IsUnit (r + ((i.val + 1 : ℕ) : ZMod d))) : k < d.minFac := by
  apply width_lt_minFac hd (r+1)
  intro i
  simpa only [Nat.cast_add, Nat.cast_one, add_assoc, add_comm, add_left_comm] using hu i

#print axioms width_lt_minFac
#print axioms offset_width_lt_minFac
end DensePrime.IntervalUnits
