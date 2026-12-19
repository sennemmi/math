import EightSeedBudgetSound
import EightSeed1271AllShortlist
import EightSeed1271Three

namespace SunDistinctPowers.EightLocal.SeedChecker
open SimpleGraph

private theorem pairScore_six_le_three {d : ℕ} (hd : 64 < d)
    (hmin : 9 < d.minFac) (x : Fin 6 → (ZMod d)ˣ) (a b : Fin 6) (hab : a≠b) :
    pairScore (residueCell x) a b ≤ 3 := by
  classical
  unfold pairScore
  rw [if_neg hab]
  let S := (Finset.univ : Finset (Fin 6 × Fin 6)).filter
    (fun p => p.1 ≠ p.2 ∧ residueCell x p.1 a = residueCell x p.2 b)
  change S.card ≤ 3
  by_cases hS : S.Nonempty
  · obtain ⟨⟨i,j⟩,hij⟩ := hS
    have h := (Finset.mem_filter.mp hij).2
    have hsub : S ⊆ rationalRowFibre 6 i j := by
      intro p hp
      have he := (Finset.mem_filter.mp hp).2
      have eq := ratios_equal (by decide : 6 ≤ 8) hd hmin x h.2 he.2
      have pos (r : Fin 6) : (0 : ℚ) < (weight r : ℚ) := by unfold weight; positivity
      have hm := (div_eq_div_iff (pos j).ne' (pos p.2).ne').mp eq
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,he.1,?_⟩
      exact_mod_cast hm.symm
    apply (Finset.card_le_card hsub).trans
    have hh := rationalRowFibre_le (by decide : 6 ≤ 6) (by decide : 6 ≤ 8) i j h.1
    by_cases hD : doublingRows i j
    · simpa [hD] using hh
    · exact (by simpa [hD] using hh : (rationalRowFibre 6 i j).card ≤ 2).trans (by decide)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS]
    simp

theorem six_unit_matching_1271 (x : Fin 6 → (ZMod 1271)ˣ) (hx : Function.Injective x) :
    ∃ σ : Equiv.Perm (Fin 6), Function.Injective (fun i => residueCell x i (σ i)) := by
  classical
  letI : Fact (1 < 1271) := ⟨by decide⟩
  by_contra hn
  have hmin : 9 < Nat.minFac 1271 := by
    have hp := Nat.minFac_prime (by decide : 1271 ≠ 1)
    have hb := Nat.minFac_dvd 1271
    by_contra! hc
    generalize he : Nat.minFac 1271 = p at hp hb hc
    have ha := hp.two_le
    interval_cases p <;> revert hb <;> decide
  have h6 : 6 < Nat.minFac 1271 := by omega
  obtain ⟨I,J,u,p,hp,hlen,hIJ,hgain,_,hlarge⟩ :=
    bad_matching_has_short_cycle (by decide) (by decide) (by decide) hmin x hx hn
  let y (i : Fin 6) := x i * (x u)⁻¹
  have hy : Function.Injective y := fun a b h => hx (mul_right_cancel h)
  have hy0 : (y u : ZMod 1271).val = 1 := by
    simpa [y] using (ZMod.val_one (n := 1271))
  have he (i a : Fin 6) :
      residueCell y i a = residueCell x i a * ((x u)⁻¹ : (ZMod 1271)ˣ) := by
    simp [residueCell,y,Units.val_mul,mul_assoc]
  have hIJ' (a b : Fin 6) (h : (residueGraph x).Adj a b) :
      residueCell y (I a b) a = residueCell y (J a b) b := by
    rw [he,he,hIJ a b h]
  have hrel (i j a b : Fin 6) :
      residueCell y i a = residueCell y j b ↔ residueCell x i a = residueCell x j b := by
    rw [he,he]
    constructor
    · intro h
      have hh := congrArg (fun z : ZMod 1271 => z * (x u : ZMod 1271)) h
      simpa [mul_assoc,← Units.val_mul] using hh
    · intro h; rw [h]
  have hE : collisionEvents (residueCell y) = collisionEvents (residueCell x) := by
    ext ⟨i,j,a,b⟩
    simp [collisionEvents,hrel]
  let A := (walkRowPairs I J p).map Prod.fst
  let B := (walkRowPairs I J p).map Prod.snd
  have hlabels : (A,B) ∈ labelPairs 6 1271 p.length :=
    walk_row_lists_in_filtered_pairs I J (by decide) x hIJ p hgain
  have hlen' : p.length = 4 := by
    have h3 := hp.three_le_length
    have h4 : p.length ≤ 4 := by simpa using hlen
    by_contra hh
    have heq : p.length = 3 := by omega
    rw [heq,no_product_label_1271_three] at hlabels
    exact List.not_mem_nil hlabels
  rw [hlen'] at hlabels
  let v (i : Fin 6) := (y i : ZMod 1271).val
  have hv : Function.Injective v := fun i j h =>
    hy (Units.val_injective (ZMod.val_injective _ h))
  let L := normalizedVertices 6 1271 A B
  let seed := L.foldr insertSeed []
  let core := p.support.dropLast.toFinset
  have hL : L = p.support.dropLast.map v := by
    rw [show L = (p.support.map v).dropLast from
      normalized_vertices_eq_support (by decide) h6 I J y hIJ' p hy0]
    simp
  have hLn : L.Nodup := by
    rw [hL]
    exact hp.nodup_dropLast_support.map hv
  have hseed : seed ∈ allSimpleSeeds 6 1271 4 := mem_allSimpleSeeds hlabels hLn
  have hs : seed ∈ seeds1271 := of_decide_eq_true
    (List.all_eq_true.mp six_all_simple_seeds_1271 seed hseed)
  have hcore : core.image v = seed.toFinset := by
    have hperm := sortedSeed_perm L
    have ht : seed.toFinset = L.toFinset := by
      ext t
      simpa using (hperm.mem_iff (a := t))
    rw [ht,hL]
    ext i
    simp only [core,Finset.mem_image,List.mem_toFinset,List.mem_map]
  have hdiag := directed_le_seedBudgetBag (by decide) h6 y hy seed
    ((sortedSeed_perm L).nodup_iff.mpr hLn) core hcore
    (pairScore_six_le_three (by decide) hmin y)
  rw [← twice_event_card_eq_directed,hE] at hdiag
  have hlt := budget_of_mem_seeds1271 hs
  omega

#print axioms six_unit_matching_1271
end SunDistinctPowers.EightLocal.SeedChecker