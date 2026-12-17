import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.Fintype.Basic

/-! The exact target of the asymptotic project. This module gives the statement
and does not assert the theorem before its dependency proofs have closed. -/

universe u
namespace SunDistinctPowers

/-- Every n-element subset, presented by an injective enumeration, admits
a permutation whose outputs are its successive positive powers. -/
def DistinctPowersAt (n : ℕ) (G : Type u) [Group G] : Prop :=
  ∀ x : Fin n → G, Function.Injective x →
    ∃ σ : Equiv.Perm (Fin n), Function.Injective (fun i => (x (σ i)) ^ (i.val + 1))

/-- The eventual form of Sun's conjecture, in any group without an
element of order from 2 to n+1, inclusive. -/
def EventualSunDistinctPowers : Prop :=
  ∃ N₁ : ℕ, ∀ n ≥ N₁, ∀ (G : Type u) [Group G],
    (∀ g : G, ¬ (2 ≤ orderOf g ∧ orderOf g ≤ n+1)) → DistinctPowersAt n G

#print axioms EventualSunDistinctPowers

end SunDistinctPowers

namespace SunDistinctPowers

/-- The two possible orientations of a two-element class cannot both collide
unless the two squared exponents already give equal powers of its generator. -/
theorem two_orientation_square_collision {G : Type u} [Group G]
    {x y : G} {i j : ℕ} (h : x^i = y^j) (h' : y^i = x^j) :
    x^(i*i) = x^(j*j) := by
  calc
    x^(i*i) = (x^i)^i := pow_mul x i i
    _ = (y^j)^i := by rw [h]
    _ = (y^i)^j := by rw [←pow_mul, ←pow_mul, Nat.mul_comm j i]
    _ = x^(j*j) := by rw [h', pow_mul]

#print axioms two_orientation_square_collision
end SunDistinctPowers


namespace SunDistinctPowers

/-- Combining fibrewise injective constructions only needs that equal
outputs force equality of the fibre labels. -/
theorem sigma_injective_of_sections {C : Type*} {X : C → Type*} {Y : Type*}
    (f : (Σ c, X c) → Y)
    (hsep : ∀ p q, f p = f q → p.1 = q.1)
    (hf : ∀ c, Function.Injective (fun x : X c => f ⟨c,x⟩)) :
    Function.Injective f := by
  intro p q h
  rcases p with ⟨c,x⟩
  rcases q with ⟨d,y⟩
  obtain rfl : c=d := hsep ⟨c,x⟩ ⟨d,y⟩ h
  obtain rfl : x=y := hf c h
  rfl

#print axioms sigma_injective_of_sections
end SunDistinctPowers

namespace SunDistinctPowers

/-- No small element orders implies that every positive exponent at most n+1
is relatively prime to the order of every finite-order element. -/
theorem coprime_small_exponent {G : Type u} [Group G] {n k : ℕ}
    (h : ∀ g : G, ¬ (2 ≤ orderOf g ∧ orderOf g ≤ n+1))
    (hk : 0 < k) (hk' : k ≤ n+1) {x : G} (hx : orderOf x ≠ 0) :
    Nat.Coprime (orderOf x) k := by
  by_contra ho
  let d := (orderOf x).gcd k
  have hd₁ : d ≠ 1 := ho
  have hd₀ : 0 < d := Nat.gcd_pos_of_pos_right _ hk
  have hd₂ : 2 ≤ d := by omega
  have hd₃ : d ≤ k := Nat.le_of_dvd hk (Nat.gcd_dvd_right _ _)
  have he := orderOf_pow_orderOf_div hx (Nat.gcd_dvd_left (orderOf x) k)
  apply h (x ^ (orderOf x / d))
  exact ⟨he.symm ▸ hd₂, he.symm ▸ hd₃.trans hk'⟩

#print axioms coprime_small_exponent
end SunDistinctPowers

namespace SunDistinctPowers

section CyclicCoordinates
variable {G : Type u} [Group G]

/-- Each generator of the same finite cyclic subgroup has a coprime
exponent relative to the fixed base generator. -/
theorem generator_coordinates (x y : G) (hx : IsOfFinOrder x)
    (hxy : Subgroup.zpowers y = Subgroup.zpowers x) :
    ∃ k : ℕ, k < orderOf x ∧ Nat.Coprime k (orderOf x) ∧ x^k=y := by
  classical
  have hy : y ∈ Subgroup.zpowers x := hxy ▸ Subgroup.mem_zpowers y
  obtain ⟨k,hk,hky⟩ := Finset.mem_image.mp (hx.mem_zpowers_iff_mem_range_orderOf.mp hy)
  refine ⟨k,Finset.mem_range.mp hk,?_,hky⟩
  apply mem_zpowers_pow_iff.mp
  rw [hky,hxy]
  exact Subgroup.mem_zpowers x

/-- Pairwise distinct weighted unit residues lift to actual group powers;
this uses only the cyclic subgroup at hand, not ambient commutativity. -/
theorem cyclic_matching_transfer {m : ℕ} (x : G) (y : Fin m → G)
    (w : Fin m → ℕ) (k : Fin m → ℕ)
    (hk : ∀ i, x^(k i)=y i) (σ : Equiv.Perm (Fin m))
    (hm : Function.Injective (fun i =>
      (w i : ZMod (orderOf x)) * (k (σ i) : ZMod (orderOf x)))) :
    Function.Injective (fun i => (y (σ i))^(w i)) := by
  intro i j h
  change (y (σ i))^(w i) = (y (σ j))^(w j) at h
  rw [← hk (σ i),← hk (σ j),← pow_mul,← pow_mul] at h
  have hc := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (pow_eq_pow_iff_modEq.mp h)
  apply hm
  simpa only [Nat.cast_mul,mul_comm] using hc

end CyclicCoordinates

#print axioms generator_coordinates
#print axioms cyclic_matching_transfer
end SunDistinctPowers

namespace SunDistinctPowers

/-- The cyclic coordinate interface assembles any coprime-unit matching
on a class back into an injective list of actual group powers. -/
theorem finite_generator_class_matching {G : Type u} [Group G] {m : ℕ}
    (x : G) (hx : IsOfFinOrder x) (y : Fin m → G) (hy : Function.Injective y)
    (hgroup : ∀ i, Subgroup.zpowers (y i) = Subgroup.zpowers x)
    (w : Fin m → ℕ)
    (hmatching : ∀ q : Fin m → (ZMod (orderOf x))ˣ, Function.Injective q →
      ∃ σ : Equiv.Perm (Fin m), Function.Injective
        (fun i => (w i : ZMod (orderOf x)) * (q (σ i) : ZMod (orderOf x)))) :
    ∃ σ : Equiv.Perm (Fin m), Function.Injective (fun i => (y (σ i))^(w i)) := by
  classical
  choose k hk hcop hpow using (fun i => generator_coordinates x (y i) hx (hgroup i))
  let q (i : Fin m) := ZMod.unitOfCoprime (k i) (hcop i)
  have hq : Function.Injective q := by
    intro i j h
    have h' := congrArg (fun u : (ZMod (orderOf x))ˣ => (u : ZMod (orderOf x)).val) h
    change ((ZMod.unitOfCoprime (k i) (hcop i): (ZMod (orderOf x))ˣ):ZMod (orderOf x)).val =
      ((ZMod.unitOfCoprime (k j) (hcop j): (ZMod (orderOf x))ˣ):ZMod (orderOf x)).val at h'
    rw [ZMod.coe_unitOfCoprime,ZMod.coe_unitOfCoprime,
      ZMod.val_natCast_of_lt (hk i),ZMod.val_natCast_of_lt (hk j)] at h'
    exact hy ((hpow i).symm.trans (by rw [h',hpow j]))
  obtain ⟨σ,hσ⟩ := hmatching q hq
  refine ⟨σ,cyclic_matching_transfer x y w k hpow σ ?_⟩
  simpa only [q,ZMod.coe_unitOfCoprime] using hσ

#print axioms finite_generator_class_matching
end SunDistinctPowers


namespace SunDistinctPowers

/-- A nontrivial finite cyclic generator has least prime divisor greater
than the full input size plus one, even if its class is far smaller. -/
theorem minFac_order_gt_bound {G : Type u} [Group G] (n : ℕ)
    (h : ∀ g : G, ¬ (2 ≤ orderOf g ∧ orderOf g ≤ n+1))
    (x : G) (hx : 1 < orderOf x) : n+1 < (orderOf x).minFac := by
  have hprime := Nat.minFac_prime (by omega : orderOf x ≠ 1)
  have he := orderOf_pow_orderOf_div (by omega : orderOf x ≠ 0) (Nat.minFac_dvd (orderOf x))
  by_contra hn
  apply h (x^(orderOf x / (orderOf x).minFac))
  rw [he]
  exact ⟨hprime.two_le,by omega⟩

#print axioms minFac_order_gt_bound
end SunDistinctPowers

namespace SunDistinctPowers

/-- A complementary pair of exponents solves its two-generator class:
the obstruction factors as (j-i)(j+i), both below every order prime. -/
theorem complementary_pair_good {G : Type u} [Group G] {n i j : ℕ}
    (h : ∀ g : G, ¬ (2 ≤ orderOf g ∧ orderOf g ≤ n+1))
    (x y : G) (hx : 1 < orderOf x) (hij : i < j) (hsum : i+j ≤ n+1) :
    x^i ≠ y^j ∨ y^i ≠ x^j := by
  classical
  by_cases hxy : x^i=y^j
  · refine Or.inr (fun hyx => ?_)
    have hsq := two_orientation_square_collision hxy hyx
    have hle : i*i ≤ j*j := Nat.mul_le_mul hij.le hij.le
    have hz : x^(j*j-i*i)=1 := by
      apply mul_left_cancel (a:=x^(i*i))
      rw [mul_one,←pow_add,Nat.add_comm (i*i),Nat.sub_add_cancel hle,← hsq]
    have hd := orderOf_dvd_of_pow_eq_one hz
    have hfac : j*j-i*i=(j-i)*(j+i) := by
      apply Int.ofNat.inj
      change ((j*j-i*i : ℕ) : ℤ) = (((j-i)*(j+i) : ℕ) : ℤ)
      simp only [Int.ofNat_sub hle, Int.ofNat_sub hij.le, Nat.cast_mul, Nat.cast_add]
      ring
    rw [hfac] at hd
    let p := (orderOf x).minFac
    have hp := Nat.minFac_prime (by omega : orderOf x ≠ 1)
    have hpd : p ∣ (j-i)*(j+i) := (Nat.minFac_dvd _).trans hd
    have hbig : n+1 < p := minFac_order_gt_bound n h x hx
    rcases hp.dvd_mul.mp hpd with hp'|hp'
    · have := Nat.le_of_dvd (by omega : 0<j-i) hp'
      omega
    · have := Nat.le_of_dvd (by omega : 0<j+i) hp'
      omega
  · exact Or.inl hxy

#print axioms complementary_pair_good
end SunDistinctPowers


namespace SunDistinctPowers

/-- The identity cannot share its cyclic-generator class with another
distinct element. Thus every non-singleton finite class has order > 1. -/
theorem order_gt_one_of_two_generators {G : Type u} [Group G] (x y : G)
    (hx : IsOfFinOrder x) (hxy : x ≠ y)
    (hgroup : Subgroup.zpowers y = Subgroup.zpowers x) : 1 < orderOf x := by
  by_contra hn
  have hh := hx.orderOf_pos
  have h₁ : orderOf x = 1 := by omega
  obtain ⟨k,hk,_,he⟩ := generator_coordinates x y hx hgroup
  have hk0 : k=0 := by omega
  apply hxy
  exact (orderOf_eq_one_iff.mp h₁).trans (by simpa [hk0] using he)

#print axioms order_gt_one_of_two_generators
end SunDistinctPowers


namespace SunDistinctPowers

/-- Raising a finite-order element to a positive small exponent preserves
its generated cyclic subgroup. In particular no two such classes collide. -/
theorem preserve_zpowers {G : Type u} [Group G] {n k : ℕ}
    (h : ∀ g : G, ¬ (2 ≤ orderOf g ∧ orderOf g ≤ n+1))
    (hk : 0<k) (hk' : k≤n+1) (x : G) (hx : IsOfFinOrder x) :
    Subgroup.zpowers (x^k) = Subgroup.zpowers x := by
  have hd : Nat.Coprime k (orderOf x) :=
    (coprime_small_exponent h hk hk' hx.orderOf_pos.ne').symm
  exact le_antisymm
    (Subgroup.zpowers_le_of_mem (Subgroup.npow_mem_zpowers x k))
    (Subgroup.zpowers_le_of_mem (mem_zpowers_pow_iff.mpr hd))

#print axioms preserve_zpowers
end SunDistinctPowers
