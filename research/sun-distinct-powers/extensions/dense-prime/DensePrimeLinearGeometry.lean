import DensePrimeLinearLattice
import Mathlib.Data.Int.NatAbs
namespace DensePrime.LinearLattice
open Finset

abbrev P (m : ℕ) := Fin m × Fin m
def coord {m : ℕ} (a : P m) : V := ((a.1.val:ℤ),(a.2.val:ℤ))
def delta {m : ℕ} (a b : P m) : V := coord a - coord b
def det (v u : V) : ℤ := v.1*u.2 - v.2*u.1

theorem delta_zero {m : ℕ} {a b : P m} (h : delta a b=0) : a=b := by
  have hx := congrArg Prod.fst h; have hy := congrArg Prod.snd h
  change (a.1.val:ℤ)-(b.1.val:ℤ)=0 at hx
  change (a.2.val:ℤ)-(b.2.val:ℤ)=0 at hy
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

theorem coord_gap {m : ℕ} (i j : Fin m) : Int.natAbs ((i.val:ℤ)-j.val)<m := by
  have hi := i.isLt; have hj := j.isLt
  by_cases h : i.val≤j.val
  · rw [Int.natAbs_natCast_sub_natCast_of_le h]; omega
  · rw [Int.natAbs_natCast_sub_natCast_of_ge (by omega)]; omega

theorem delta_height {m : ℕ} (a b : P m) : height (delta a b)<m :=
  max_lt (coord_gap a.1 b.1) (coord_gap a.2 b.2)

theorem det_gap {m : ℕ} (v : V) (a b : P m) :
    det v (coord a)-det v (coord b) ≤ (2*m*height v : ℕ) := by
  have coord_bound (i j : Fin m) : |(i.val:ℤ)-j.val|≤(m:ℤ) := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast (coord_gap i j).le
  have vx : |v.1|≤(height v:ℤ) := by rw [← Int.natCast_natAbs]; exact_mod_cast le_max_left v.1.natAbs v.2.natAbs
  have vy : |v.2|≤(height v:ℤ) := by rw [← Int.natCast_natAbs]; exact_mod_cast le_max_right v.1.natAbs v.2.natAbs
  let A : ℤ := v.1*((a.2.val:ℤ)-b.2.val)
  let B : ℤ := v.2*((a.1.val:ℤ)-b.1.val)
  have tr : det v (coord a) - det v (coord b) = A-B := by dsimp [A,B,det,coord]; ring
  have ha : |A|≤(height v:ℤ)*m := by
    dsimp [A]; rw [abs_mul]
    exact mul_le_mul vx (coord_bound _ _) (abs_nonneg _) (by positivity)
  have hb : |B|≤(height v:ℤ)*m := by
    dsimp [B]; rw [abs_mul]
    exact mul_le_mul vy (coord_bound _ _) (abs_nonneg _) (by positivity)
  have hA := le_abs_self A; have hB := le_abs_self (-B); rw [abs_neg] at hB
  rw [tr]; push_cast; linarith

theorem det_same_mod {p m : ℕ} {z : (ZMod p)ˣ} {v : V} {a b : P m}
    (hv : along z v) (hab : along z (delta a b)) :
    (det v (coord a):ZMod p)=(det v (coord b):ZMod p) := by
  change (v.2:ZMod p) = (z:ZMod p)*(v.1:ZMod p) at hv
  change (((a.2.val:ℤ)-b.2.val:ℤ):ZMod p)=(z:ZMod p)*(((a.1.val:ℤ)-b.1.val:ℤ):ZMod p) at hab
  push_cast at hab
  simp only [det,coord,Int.cast_sub,Int.cast_mul,Int.cast_natCast]
  rw [hv]
  linear_combination (v.1:ZMod p)*hab

theorem same_cast_bucket {p i j : ℕ} (he : (i:ZMod p)=(j:ZMod p)) (hq : i/p=j/p) :
    i=j := by
  have em := (ZMod.natCast_eq_natCast_iff' i j p).mp he
  calc
    i = i%p+p*(i/p) := (Nat.mod_add_div i p).symm
    _ = j%p+p*(j/p) := by rw [em,hq]
    _ = j := Nat.mod_add_div j p

theorem close_bucket {b i j : ℕ} (hb : 0<b) (hq : i/b=j/b) :
    Int.natAbs ((i:ℤ)-j)<b := by
  have hi := Nat.mod_add_div i b; rw [hq] at hi
  have hj := Nat.mod_add_div j b
  have ri := Nat.mod_lt i hb; have rj := Nat.mod_lt j hb
  by_cases hij : i≤j
  · rw [Int.natAbs_natCast_sub_natCast_of_le hij]; omega
  · rw [Int.natAbs_natCast_sub_natCast_of_ge (by omega)]; omega

/-- On one determinant line, a difference has the same dominant coordinate
as the chosen vector. -/
theorem parallel_gap {m : ℕ} (v : V) (a b : P m) (hv : 0<height v)
    (he : det v (coord a)=det v (coord b)) :
    height (delta a b) = (if v.2.natAbs≤v.1.natAbs then
      Int.natAbs ((a.1.val:ℤ)-b.1.val) else Int.natAbs ((a.2.val:ℤ)-b.2.val)) := by
  let dx : ℤ := a.1.val-b.1.val
  let dy : ℤ := a.2.val-b.2.val
  have e : v.1*dy=v.2*dx := by
    dsimp [dx,dy]; dsimp [det,coord] at he; linarith
  have eq := congrArg Int.natAbs e
  simp only [Int.natAbs_mul] at eq
  change max dx.natAbs dy.natAbs = _
  unfold height at hv
  split_ifs with hs
  · apply max_eq_left
    apply Nat.le_of_mul_le_mul_left _ (show 0<v.1.natAbs by omega)
    exact eq.trans_le (Nat.mul_le_mul_right _ hs)
  · apply max_eq_right
    apply Nat.le_of_mul_le_mul_left _ (show 0<v.2.natAbs by omega)
    exact eq.symm.trans_le (Nat.mul_le_mul_right _ (by omega))

#print axioms det_gap
#print axioms parallel_gap
end DensePrime.LinearLattice

