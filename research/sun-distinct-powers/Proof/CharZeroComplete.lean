import CharZeroGlobal
import OrbitSlots

namespace SunDistinctPowers.CharZeroModule
open Polynomial

/-- The characteristic-zero matching theorem: pairwise distinct labels
can be assigned to pairwise distinct rational shifted weights when there
are at least three of them, over their single-polynomial Away ring. -/
theorem char_zero_module_matching {n : ℕ} (hm : 3≤n) (a : Fin n → ℚ)
    (ha : Function.Injective a) (M : Type*) [AddCommGroup M] [Module (BlockRing a) M]
    (x : Fin n → M) (hx : Function.Injective x) :
    ∃ σ : Equiv.Perm (Fin n), Function.Injective (fun i =>
      (algebraMap ℚ[X] (BlockRing a) (X+C (a i))) • x (σ i)) := by
  classical
  let S : Setoid (Fin n) :=
    ⟨fun i j => unitOrbit (R:=BlockRing a) (x i) (x j),
      ⟨fun i => unitOrbit_refl (x i),fun h => unitOrbit_symm h,fun h k => unitOrbit_trans h k⟩⟩
  let K := Quotient S
  let key : Fin n → K := Quotient.mk S
  letI : Fintype K := Fintype.ofFinite K
  have hrep : ∀ c : K, ∃ i : Fin n, key i=c := Quotient.mk_surjective
  choose rep hrep using hrep
  let base (c : K) := x (rep c)
  have horb (i : Fin n) : unitOrbit (R:=BlockRing a) (base (key i)) (x i) :=
    Quotient.exact (hrep (key i))
  choose labels hlab using horb
  apply matching_of_orbit_allocation a ha x hx key base labels
    (fun i => (hlab i).symm)
  · intro i j h
    exact Quotient.sound h
  · intro ban
    exact orbit_allocator hm a ha key ban

#print axioms char_zero_module_matching
end SunDistinctPowers.CharZeroModule
