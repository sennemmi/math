import EightSeedBudgetSound
import EightSeed1271AllShortlist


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

/-- A short-cycle certificate for any allowed six-column modulus above
216, where three-step witnesses are impossible by exact no-wrap. -/
theorem six_unit_matching_of_simple_seed_bound {d : ℕ} (hd : 216 < d)
    (hmin : 9 < d.minFac)
    (cert : ∀ s ∈ allSimpleSeeds 6 d 4, seedBudgetBag 6 d (ratioBag 6 d) s < 60)
    (x : Fin 6 → (ZMod d)ˣ) (hx : Function.Injective x) :
    ∃ σ : Equiv.Perm (Fin 6), Function.Injective (fun i => residueCell x i (σ i)) := by
  classical
  letI : Fact (1 < d) := ⟨by omega⟩
  letI : NeZero d := ⟨by omega⟩
  by_contra hn
  have h6 : 6 < Nat.minFac d := by omega
  obtain ⟨I,J,u,p,hp,hlen,hIJ,hgain,_,hlarge⟩ :=
    bad_matching_has_short_cycle (by decide) (by decide) (by omega) hmin x hx hn
  let y (i : Fin 6) := x i * (x u)⁻¹
  have hy : Function.Injective y := fun a b h => hx (mul_right_cancel h)
  have hy0 : (y u : ZMod d).val = 1 := by
    simpa [y] using (ZMod.val_one (n := d))
  have he (i a : Fin 6) :
      residueCell y i a = residueCell x i a * ((x u)⁻¹ : (ZMod d)ˣ) := by
    simp [residueCell,y,Units.val_mul,mul_assoc]
  have hIJ' (a b : Fin 6) (h : (residueGraph x).Adj a b) :
      residueCell y (I a b) a = residueCell y (J a b) b := by
    rw [he,he,hIJ a b h]
  have hrel (i j a b : Fin 6) :
      residueCell y i a = residueCell y j b ↔ residueCell x i a = residueCell x j b := by
    rw [he,he]
    constructor
    · intro h
      have hh := congrArg (fun z : ZMod d => z * (x u : ZMod d)) h
      simpa [mul_assoc,← Units.val_mul] using hh
    · intro h; rw [h]
  have hE : collisionEvents (residueCell y) = collisionEvents (residueCell x) := by
    ext ⟨i,j,a,b⟩
    simp [collisionEvents,hrel]
  let A := (walkRowPairs I J p).map Prod.fst
  let B := (walkRowPairs I J p).map Prod.snd
  have hlabels : (A,B) ∈ labelPairs 6 d p.length :=
    walk_row_lists_in_filtered_pairs I J (by decide) x hIJ p hgain
  have hlen' : p.length = 4 := by
    have h3 := hp.three_le_length
    have h4 : p.length ≤ 4 := by simpa using hlen
    by_contra hh
    have heq : p.length = 3 := by omega
    let N (a b : Fin 6) := weight (I a b)
    let D (a b : Fin 6) := weight (J a b)
    have hw (i : Fin 6) : weight i ≤ 6 := by
      unfold weight
      have := i.isLt
      omega
    have hN := walkNumerator_le N (fun a b _ => hw (I a b)) p
    have hD := walkNumerator_le D (fun a b _ => hw (J a b)) p
    rw [heq] at hN hD
    have hN' : walkNumerator N p < d := lt_of_le_of_lt hN hd
    have hD' : walkNumerator D p < d := lt_of_le_of_lt hD hd
    have ht := walk_telescopes N D x hIJ p
    have hc : (walkNumerator N p : ZMod d) = (walkNumerator D p : ZMod d) := by
      have hh := congrArg (fun z : ZMod d => z * ((x u)⁻¹ : (ZMod d)ˣ)) ht
      simpa [mul_assoc,← Units.val_mul] using hh
    have hv := congrArg ZMod.val hc
    rw [ZMod.val_natCast_of_lt hN',ZMod.val_natCast_of_lt hD'] at hv
    exact hgain hv
  rw [hlen'] at hlabels
  let v (i : Fin 6) := (y i : ZMod d).val
  have hv : Function.Injective v := fun i j h =>
    hy (Units.val_injective (ZMod.val_injective _ h))
  let L := normalizedVertices 6 d A B
  let seed := L.foldr insertSeed []
  let core := p.support.dropLast.toFinset
  have hL : L = p.support.dropLast.map v := by
    rw [show L = (p.support.map v).dropLast from
      normalized_vertices_eq_support (by omega) h6 I J y hIJ' p hy0]
    simp
  have hLn : L.Nodup := by
    rw [hL]
    exact hp.nodup_dropLast_support.map hv
  have hseed : seed ∈ allSimpleSeeds 6 d 4 := mem_allSimpleSeeds hlabels hLn
  have hlt := cert seed hseed
  have hcore : core.image v = seed.toFinset := by
    have hperm := sortedSeed_perm L
    have ht : seed.toFinset = L.toFinset := by
      ext t
      simpa using (hperm.mem_iff (a := t))
    rw [ht,hL]
    ext i
    simp only [core,Finset.mem_image,List.mem_toFinset,List.mem_map]
  have hdiag := directed_le_seedBudgetBag (by omega) h6 y hy seed
    ((sortedSeed_perm L).nodup_iff.mpr hLn) core hcore
    (pairScore_six_le_three (by omega) hmin y)
  rw [← twice_event_card_eq_directed,hE] at hdiag
  omega

#print axioms six_unit_matching_of_simple_seed_bound
end SunDistinctPowers.EightLocal.SeedChecker