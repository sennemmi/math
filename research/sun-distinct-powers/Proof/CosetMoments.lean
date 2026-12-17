import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

namespace SunPower

open Finset
variable {R : Type*} [CommRing R]

def firstMoment (r : R) (m : ℕ) : R :=
  ∑ j ∈ range m, (r + (j : R) + 1)

def secondMoment (r : R) (m : ℕ) : R :=
  ∑ j ∈ range m, (r + (j : R) + 1)^2

theorem two_firstMoment (r : R) (m : ℕ) :
    2 * firstMoment r m = (m:R) * (2*r + (m:R) + 1) := by
  induction m with
  | zero => simp [firstMoment]
  | succ m hm =>
    rw [show firstMoment r (m+1) = firstMoment r m + (r+(m:R)+1) by
      simp [firstMoment, Finset.sum_range_succ]]
    simp only [Nat.cast_succ]
    linear_combination hm

theorem six_secondMoment (r : R) (m : ℕ) :
    6 * secondMoment r m =
      (m:R)*(6*r^2 + 6*r*((m:R)+1) + ((m:R)+1)*(2*(m:R)+1)) := by
  induction m with
  | zero => simp [secondMoment]
  | succ m hm =>
    rw [show secondMoment r (m+1) = secondMoment r m + (r+(m:R)+1)^2 by
      simp [secondMoment, Finset.sum_range_succ]]
    simp only [Nat.cast_succ]
    linear_combination hm

theorem consecutive_moment_identity (r : R) (m : ℕ) :
    12*(m:R)*secondMoment r m - 12*(firstMoment r m)^2 =
      (m:R)^2*((m:R)^2-1) := by
  linear_combination 2*(m:R)*(six_secondMoment r m) -
    3*(2*firstMoment r m + (m:R)*(2*r+(m:R)+1))*(two_firstMoment r m)

theorem no_two_zero_moments (p m : ℕ) [Fact p.Prime] (hm : 3 ≤ m) (hp : m+1<p)
    (r : ZMod p) : ¬ (firstMoment r m = 0 ∧ secondMoment r m = 0) := by
  rintro ⟨h1,h2⟩
  have h := consecutive_moment_identity r m
  have hsq : (m : ZMod p)^2 * ((m : ZMod p)^2-1) = 0 := by simpa [h1,h2] using h.symm
  have hm_pos : 0 < m := by omega
  have hp_m : m < p := by omega
  have hm_ : (m : ZMod p) ≠ 0 := by
    intro hz
    have hv := congrArg ZMod.val hz
    rw [ZMod.val_natCast_of_lt hp_m, ZMod.val_zero] at hv
    omega
  have hplus : ((m : ZMod p) + 1) ≠ 0 := by
    intro hz
    have hv := congrArg ZMod.val hz
    rw [← Nat.cast_succ, ZMod.val_natCast_of_lt hp, ZMod.val_zero] at hv
    omega
  have hminus : ((m : ZMod p) - 1) ≠ 0 := by
    intro hz
    have he : (m : ZMod p) = 1 := sub_eq_zero.mp hz
    have hv := congrArg ZMod.val he
    have hp1 : 1 < p := by omega
    rw [ZMod.val_natCast_of_lt hp_m, ← Nat.cast_one (R := ZMod p),
      ZMod.val_natCast_of_lt hp1] at hv
    omega
  apply (mul_ne_zero (pow_ne_zero (2 : ℕ) hm_) (mul_ne_zero hminus hplus))
  convert hsq using 1; ring

theorem no_nonsquare_multiplier (p m : ℕ) [Fact p.Prime] (hm : 3 ≤ m)
    (hp : m+1<p) (r a : ZMod p) (ha : a^2 ≠ 1)
    (π : Equiv.Perm (Fin m))
    (hπ : ∀ i, r + ((π i).val : ZMod p) + 1 = a*(r+(i.val:ZMod p)+1)) : False := by
  classical
  let v : Fin m → ZMod p := fun i => r+(i.val:ZMod p)+1
  have h1 : a * ∑ i, v i = ∑ i, v i := by
    calc
      _ = ∑ i, a * v i := Finset.mul_sum ..
      _ = ∑ i, v (π i) := Finset.sum_congr rfl (fun i _ => (hπ i).symm)
      _ = _ := Equiv.sum_comp π v
  have h2 : a^2 * (∑ i, v i ^ 2) = ∑ i, v i ^ 2 := by
    calc
      _ = ∑ i, a^2 * v i ^ 2 := Finset.mul_sum ..
      _ = ∑ i, v (π i) ^ 2 := Finset.sum_congr rfl (fun i _ => by
        rw [← mul_pow]
        exact congrArg (fun z : ZMod p => z^2) (hπ i).symm)
      _ = _ := Equiv.sum_comp π (fun i => v i ^ 2)
  have ha' : a ≠ 1 := fun h => ha (by simp [h])
  have hzero₁ : (a-1) * (∑ i, v i) = 0 := calc
    _ = a*(∑ i, v i) - (∑ i, v i) := by ring
    _ = 0 := sub_eq_zero.mpr h1
  have hzero₂ : (a^2-1) * (∑ i, v i ^ 2) = 0 := calc
    _ = a^2*(∑ i, v i ^ 2) - (∑ i, v i ^ 2) := by ring
    _ = 0 := sub_eq_zero.mpr h2
  have hS₁ := (mul_eq_zero.mp hzero₁).resolve_left (sub_ne_zero.mpr ha')
  have hS₂ := (mul_eq_zero.mp hzero₂).resolve_left (sub_ne_zero.mpr ha)
  apply no_two_zero_moments p m hm hp r
  have hi : (∑ i : Fin m, v i) = firstMoment r m :=
    Fin.sum_univ_eq_sum_range (fun k : ℕ => r+(k:ZMod p)+1) m
  have hj : (∑ i : Fin m, v i ^ 2) = secondMoment r m :=
    Fin.sum_univ_eq_sum_range (fun k : ℕ => (r+(k:ZMod p)+1)^2) m
  exact ⟨hi.symm.trans hS₁, hj.symm.trans hS₂⟩

end SunPower

#print axioms SunPower.consecutive_moment_identity
#print axioms SunPower.no_two_zero_moments
#print axioms SunPower.no_nonsquare_multiplier

namespace SunPower

/-- Any three distinct residues contain a multiplier whose square is not one. -/
theorem one_of_three_nonsquare {p : ℕ} [Fact p.Prime] (a b c : ZMod p)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    a^2 ≠ 1 ∨ b^2 ≠ 1 ∨ c^2 ≠ 1 := by
  by_contra hn
  push_neg at hn
  have root (x : ZMod p) (hx : x^2 = 1) : x = 1 ∨ x = -1 := by
    have h : (x-1)*(x+1) = 0 := by linear_combination hx
    rcases mul_eq_zero.mp h with h | h
    · exact Or.inl (sub_eq_zero.mp h)
    · exact Or.inr (by linear_combination h)
  rcases root a hn.1 with ha | ha <;>
    rcases root b hn.2.1 with hb | hb <;>
    rcases root c hn.2.2 with hc | hc <;>
    simp_all

/-- A group of multipliers with three distinct images cannot stabilize the
projected interval, as soon as its action is represented by permutations. -/
theorem three_multipliers_impossible (p m : ℕ) [Fact p.Prime]
    (hm : 3 ≤ m) (hp : m+1 < p) (r a b c : ZMod p)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (stable : ∀ t ∈ ({a,b,c} : Set (ZMod p)), ∃ π : Equiv.Perm (Fin m),
      ∀ i, r + ((π i).val : ZMod p) + 1 = t*(r+(i.val:ZMod p)+1)) : False := by
  rcases one_of_three_nonsquare a b c hab hac hbc with ha | hb | hc
  · obtain ⟨π,hπ⟩ := stable a (by simp)
    exact no_nonsquare_multiplier p m hm hp r a ha π hπ
  · obtain ⟨π,hπ⟩ := stable b (by simp)
    exact no_nonsquare_multiplier p m hm hp r b hb π hπ
  · obtain ⟨π,hπ⟩ := stable c (by simp)
    exact no_nonsquare_multiplier p m hm hp r c hc π hπ

#print axioms one_of_three_nonsquare
#print axioms three_multipliers_impossible

end SunPower

namespace SunPower

/-- Consecutive offsets are injective modulo p as long as the block has
length at most p. The starting offset need not be an ordinary integer. -/
theorem interval_mod_injective (p m : ℕ) (hm : m ≤ p) (r : ZMod p) :
    Function.Injective (fun i : Fin m => r+(i.val : ZMod p)+1) := by
  intro i j h
  have hcast : (i.val : ZMod p) = (j.val : ZMod p) :=
    add_left_cancel (add_right_cancel h)
  have hv := congrArg ZMod.val hcast
  rw [ZMod.val_natCast_of_lt (lt_of_lt_of_le i.isLt hm),
    ZMod.val_natCast_of_lt (lt_of_lt_of_le j.isLt hm)] at hv
  exact Fin.ext hv

/-- Multiplication by a nonzero residue that carries the block into itself
induces a permutation, even if it was not supplied as one. -/
theorem of_closed_multiplier (p m : ℕ) [Fact p.Prime] (hm : m ≤ p)
    (r t : ZMod p) (ht : t ≠ 0)
    (hc : ∀ i : Fin m, ∃ j : Fin m,
      r+(j.val:ZMod p)+1=t*(r+(i.val:ZMod p)+1)) :
    ∃ π : Equiv.Perm (Fin m),
      ∀ i, r+((π i).val:ZMod p)+1=t*(r+(i.val:ZMod p)+1) := by
  classical
  choose f hf using hc
  have hI : Function.Injective f := by
    intro i j he
    apply interval_mod_injective p m hm r
    apply mul_left_cancel₀ ht
    rw [← hf i, ← hf j, he]
  exact ⟨Equiv.ofBijective f ⟨hI, Finite.surjective_of_injective hI⟩, hf⟩

#print axioms interval_mod_injective
#print axioms of_closed_multiplier
end SunPower

namespace SunPower

/-- Projected first exception: the interval cannot be a coset in the
multiplicative group of the prime field. -/
theorem interval_not_unit_coset (p m : ℕ) [Fact p.Prime] (hm : 3 ≤ m)
    (hp : m+1 < p) (r : ZMod p) (u : Fin m → (ZMod p)ˣ)
    (hu : ∀ i, (u i : ZMod p)=r+(i.val : ZMod p)+1)
    (H : Subgroup (ZMod p)ˣ) (g : (ZMod p)ˣ)
    (hcos : ∀ x, (∃ i, u i=x) ↔ ∃ h : H, g*h.val=x) : False := by
  let i₀ : Fin m := ⟨0,by omega⟩
  let i₁ : Fin m := ⟨1,by omega⟩
  let i₂ : Fin m := ⟨2,by omega⟩
  have hI : Function.Injective u := by
    intro i j h
    apply interval_mod_injective p m (by omega) r
    simpa only [hu] using congrArg (fun x : (ZMod p)ˣ => (x : ZMod p)) h
  obtain ⟨a,ha⟩ := (hcos (u i₀)).mp ⟨i₀,rfl⟩
  obtain ⟨b,hb⟩ := (hcos (u i₁)).mp ⟨i₁,rfl⟩
  obtain ⟨c,hc⟩ := (hcos (u i₂)).mp ⟨i₂,rfl⟩
  have diff {i j : Fin m} {v w : H} (hi : g*v.val=u i) (hj : g*w.val=u j)
      (hij : i≠j) : ((v.val : (ZMod p)ˣ) : ZMod p) ≠ ((w.val : (ZMod p)ˣ) : ZMod p) := by
    intro h
    have h' := Units.val_injective h
    apply hij
    exact hI (hi.symm.trans (by rw [h',hj]))
  have stab (v : H) : ∃ π : Equiv.Perm (Fin m),
      ∀ i, r+((π i).val:ZMod p)+1=(v.val : ZMod p)*(r+(i.val:ZMod p)+1) := by
    apply of_closed_multiplier p m (by omega) r (v.val : ZMod p) (Units.ne_zero _)
    intro i
    obtain ⟨h,hh⟩ := (hcos (u i)).mp ⟨i,rfl⟩
    have hv : g*(v*h).val = v.val*u i := by rw [← hh]; change g*(v.val*h.val)=v.val*(g*h.val); ac_rfl
    obtain ⟨j,hj⟩ := (hcos (v.val*u i)).mpr ⟨v*h,hv⟩
    exact ⟨j, by simpa only [Units.val_mul, hu] using congrArg (fun x : (ZMod p)ˣ => (x : ZMod p)) hj⟩
  refine three_multipliers_impossible p m hm hp r (a.val : ZMod p)
    (b.val : ZMod p) (c.val : ZMod p) (diff ha hb (by intro h; have hz := congrArg Fin.val h; change 0 = 1 at hz; omega))
    (diff ha hc (by intro h; have hz := congrArg Fin.val h; change 0 = 2 at hz; omega))
    (diff hb hc (by intro h; have hz := congrArg Fin.val h; change 1 = 2 at hz; omega)) ?_
  intro x hx
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with hx | hx | hx
  · subst x; exact stab a
  · subst x; exact stab b
  · subst x; exact stab c

#print axioms interval_not_unit_coset
end SunPower


namespace SunPower

/-- Projected second exception: even before considering the two deleted
points, an injective sequence of at least three field elements cannot
be contained in a translate of the square roots of one. -/
theorem interval_not_translated_two_torsion (p m : ℕ) [Fact p.Prime]
    (hm : 3 ≤ m) (hp : m ≤ p) (r g : ZMod p)
    (f : Fin m → ZMod p)
    (hf : ∀ i, r+(i.val:ZMod p)+1 = g*f i)
    (h2 : ∀ i, (f i)^2=1) : False := by
  let i : Fin m := ⟨0, by omega⟩
  let j : Fin m := ⟨1, by omega⟩
  let k : Fin m := ⟨2, by omega⟩
  have hinj : Function.Injective f := by
    intro x y h
    apply interval_mod_injective p m hp r
    exact (hf x).trans ((congrArg (fun a : ZMod p => g*a) h).trans (hf y).symm)
  have hij : i ≠ j := by
    intro h
    have hh := congrArg Fin.val h
    change 0 = 1 at hh
    omega
  have hik : i ≠ k := by
    intro h
    have hh := congrArg Fin.val h
    change 0 = 2 at hh
    omega
  have hjk : j ≠ k := by
    intro h
    have hh := congrArg Fin.val h
    change 1 = 2 at hh
    omega
  rcases one_of_three_nonsquare (f i) (f j) (f k)
    (fun h => hij (hinj h)) (fun h => hik (hinj h)) (fun h => hjk (hinj h)) with h|h|h
  · exact h (h2 i)
  · exact h (h2 j)
  · exact h (h2 k)

#print axioms interval_not_translated_two_torsion
end SunPower

