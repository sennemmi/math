import EightShortObstruction

namespace SunDistinctPowers.EightLocal
open SimpleGraph

/-- Possible products of at most B weights from 1 through m. Weight
one permits padding to exactly B. Deduplication is only computational. -/
def weightProducts (m : ℕ) : ℕ → Finset ℕ
  | 0 => {1}
  | B+1 => (weightProducts m B).biUnion (fun p => (Finset.Icc 1 m).image fun w => w*p)

theorem one_mem_weightProducts {m : ℕ} (hm : 0 < m) (B : ℕ) :
    1 ∈ weightProducts m B := by
  induction B with
  | zero => simp [weightProducts]
  | succ B ih =>
    apply Finset.mem_biUnion.mpr
    exact ⟨1,ih,Finset.mem_image.mpr ⟨1,by simp; omega,by simp⟩⟩

theorem walkNumerator_mem_weightProducts {V : Type*} {G : SimpleGraph V} {m : ℕ}
    (hm : 0 < m) (N : V → V → ℕ)
    (h : ∀ u v, G.Adj u v → 1 ≤ N u v ∧ N u v ≤ m)
    {u v : V} (p : G.Walk u v) {B : ℕ} (hB : p.length ≤ B) :
    walkNumerator N p ∈ weightProducts m B := by
  induction B generalizing u v with
  | zero =>
    have hp : p.Nil := Walk.length_eq_zero_iff.mp (by omega)
    cases hp
    simp [walkNumerator,weightProducts]
  | succ B ih =>
    cases p with
    | nil => exact one_mem_weightProducts hm _
    | @cons u v w e p =>
      have hp : p.length ≤ B := by simpa using hB
      exact Finset.mem_biUnion.mpr ⟨walkNumerator N p,ih p hp,
        Finset.mem_image.mpr ⟨N u v,Finset.mem_Icc.mpr (h _ _ e),rfl⟩⟩

/-- A failed six/seven/eight-slot instance forces the modulus to
divide a positive difference of two short products. -/
theorem bad_matching_divides_product_difference {m d : ℕ} (hm : 6 ≤ m) (hm8 : m ≤ 8)
    (hd : 64 < d) (hmin : 9 < d.minFac) (x : Fin m → (ZMod d)ˣ)
    (hx : Function.Injective x)
    (hn : ¬ ∃ σ : Equiv.Perm (Fin m), Function.Injective
      (fun i => residueCell x i (σ i))) :
    ∃ a ∈ weightProducts m (if m=8 then 5 else 4),
      ∃ b ∈ weightProducts m (if m=8 then 5 else 4), b < a ∧ d ∣ a-b := by
  classical
  obtain ⟨I,J,u,p,hp,hlen,hIJ,hne,_,_⟩ :=
    bad_matching_has_short_cycle hm hm8 hd hmin x hx hn
  let N (a b : Fin m) := weight (I a b)
  let D (a b : Fin m) := weight (J a b)
  have hh (i : Fin m) : 1 ≤ weight i ∧ weight i ≤ m := by unfold weight; have := i.isLt; omega
  have ha := walkNumerator_mem_weightProducts (by omega) N (fun a b _ => hh (I a b)) p hlen
  have hb := walkNumerator_mem_weightProducts (by omega) D (fun a b _ => hh (J a b)) p hlen
  have ht := walk_telescopes N D x hIJ p
  have hc : (walkNumerator N p : ZMod d) = (walkNumerator D p : ZMod d) := by
    have he := congrArg (fun z : ZMod d => z * ((x u)⁻¹ : (ZMod d)ˣ)) ht
    simpa [mul_assoc,← Units.val_mul] using he
  have hmod := (ZMod.natCast_eq_natCast_iff _ _ _).mp hc
  rcases lt_or_gt_of_ne hne with hlt|hlt
  · exact ⟨_,hb,_,ha,hlt,hmod.dvd'⟩
  · exact ⟨_,ha,_,hb,hlt,hmod.symm.dvd'⟩

#print axioms bad_matching_divides_product_difference
end SunDistinctPowers.EightLocal
