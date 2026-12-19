import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Tactic

/-! Directions of ratio-lines on a prime torus.
The shell count is finite: only the perimeter of an integer square is used. -/
namespace DensePrime.LinearLattice
open Finset

abbrev V := ℤ × ℤ
def height (v : V) : ℕ := max v.1.natAbs v.2.natAbs
def along {p : ℕ} (z : (ZMod p)ˣ) (v : V) : Prop :=
  (v.2 : ZMod p) = (z:ZMod p)*(v.1:ZMod p)

private theorem length_exists {p : ℕ} [Fact p.Prime] (z : (ZMod p)ˣ) :
    ∃ b : ℕ, ∃ v : V, v ≠ 0 ∧ along z v ∧ height v = b := by
  have pp := (Fact.out : p.Prime).pos
  refine ⟨height ((p:ℤ),0), ((p:ℤ),0), ?_, ?_, rfl⟩
  · intro eq
    have := congrArg Prod.fst eq
    change (p:ℤ)=0 at this
    omega
  · simp [along]

noncomputable def short {p : ℕ} [Fact p.Prime] (z : (ZMod p)ˣ) : ℕ := by
  classical exact Nat.find (length_exists z)

theorem witness {p : ℕ} [Fact p.Prime] (z : (ZMod p)ˣ) :
    ∃ v : V, v≠0 ∧ along z v ∧ height v=short z := by
  classical exact Nat.find_spec (length_exists z)

theorem minimal {p : ℕ} [Fact p.Prime] {z : (ZMod p)ˣ} {v : V}
    (hne : v≠0) (hv : along z v) : short z≤height v := by
  classical exact Nat.find_min' (length_exists z) ⟨v,hne,hv,rfl⟩

theorem positive {p : ℕ} [Fact p.Prime] (z : (ZMod p)ˣ) : 0<short z := by
  obtain ⟨v,hne,_,hv⟩ := witness z
  by_contra! hz
  have eq : height v=0 := by omega
  have hxy := (max_le_iff.mp (show max v.1.natAbs v.2.natAbs≤0 from eq.le))
  apply hne
  apply Prod.ext <;> apply Int.natAbs_eq_zero.mp <;> omega

theorem int_eq_zero_of_cast {p : ℕ} {a : ℤ} (ha : a.natAbs<p)
    (he : (a:ZMod p)=0) : a=0 := by
  by_contra hn
  have h := Int.natAbs_le_of_dvd_ne_zero ((ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp he) hn
  simp only [Int.natAbs_natCast] at h
  omega

end DensePrime.LinearLattice
