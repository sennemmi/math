import EightSeedAllPairs
import EightHistogramSound
import EightSeedFewMax

namespace SunDistinctPowers.EightLocal.SeedChecker
open scoped BigOperators

private theorem sumMap_eq {α : Type*} [DecidableEq α] (f : α → ℕ)
    (s : List α) (hn : s.Nodup) :
    (s.map f).sum = ∑ i ∈ s.toFinset, f i := by
  induction s with
  | nil => simp
  | cons b s ih =>
    have ⟨hb,hs⟩ := List.nodup_cons.mp hn
    rw [List.map_cons,List.sum_cons,ih hs,List.toFinset_cons,Finset.sum_insert]
    simpa using hb

theorem directed_le_seedBudgetBag {m d : ℕ} (hd : 1 < d) (hm : m < d.minFac)
    (x : Fin m → (ZMod d)ˣ) (hx : Function.Injective x)
    (s : List ℕ) (hs : s.Nodup) (core : Finset (Fin m))
    (hcore : core.image (fun i => (x i : ZMod d).val) = s.toFinset)
    (hC : ∀ i j, i ≠ j → pairScore (residueCell x) i j ≤ 3) :
    directedScore (pairScore (residueCell x)) Finset.univ ≤
      seedBudgetBag m d (ratioBag m d) s := by
  classical
  letI : NeZero d := ⟨by omega⟩
  let v (i : Fin m) := (x i : ZMod d).val
  let S := pairScore (residueCell x)
  let bag := s.flatMap fun a => (ratioBag m d).map fun r => (a*r)%d
  let ext := bag.filter fun b => !s.contains b
  let heavy : Finset (Fin m) := Finset.univ.filter fun i => v i ∈ exteriorHeavy ext
  have hv : Function.Injective v := by
    intro i j h
    apply hx
    apply Units.val_injective
    exact (ZMod.val_injective d) h
  have hvlt (i : Fin m) : v i < d := ZMod.val_lt _
  have hc : core.card = s.length := by
    rw [← Finset.card_image_of_injOn hv.injOn,hcore,List.toFinset_card_of_nodup hs]
  have hcross (j : Fin m) : (∑ i ∈ core, S i j) = bag.count (v j) := by
    rw [seedBag_count_eq hd hm (hvlt j),sumMap_eq _ _ hs,← hcore,Finset.sum_image hv.injOn]
    apply Finset.sum_congr rfl
    intro i _
    exact (rowFibreListScore_eq_pairScore_all hd hm x i j).symm
  have hstart : directedScore S core = (s.map fun b => bag.count b).sum := by
    unfold directedScore
    rw [Finset.sum_comm]
    simp_rw [hcross]
    rw [sumMap_eq _ _ hs,← hcore,Finset.sum_image hv.injOn]
  have hH : heavy.card ≤ (exteriorHeavy ext).card := by
    exact Finset.card_le_card_of_injOn v (fun i hi => (Finset.mem_filter.mp hi).2) hv.injOn
  have hB (j : Fin m) (hj : j ∉ core) : bag.count (v j) = ext.count (v j) := by
    have he : v j ∉ s := by
      intro hh
      have : v j ∈ core.image v := by rw [hcore]; exact List.mem_toFinset.mpr hh
      obtain ⟨i,hi,he⟩ := Finset.mem_image.mp this
      exact hj (hv he ▸ hi)
    unfold ext
    simp only [List.count_eq_countP,List.countP_filter]
    simp only [List.countP_eq_length_filter]
    congr 1
    apply List.filter_congr
    intro b _
    by_cases hb : b = v j <;> simp [hb,he]
  have hM : ∀ j ∈ (Finset.univ : Finset (Fin m)), j ∉ core →
      (∑ i ∈ core, S i j) ≤ exteriorMax ext-1 + if j ∈ heavy then 1 else 0 := by
    intro j _ hj
    rw [hcross,hB j hj]
    simpa [heavy] using exterior_count_le ext (v j)
  have hbound := score_bound_of_seed_few_max S (pairScore_symm _) (by simp [S,pairScore])
      (Finset.subset_univ core) (fun i _ j _ hij => hC i j hij) hM
  rw [hstart,hc,Finset.card_univ,Fintype.card_fin] at hbound
  apply hbound.trans
  apply Nat.add_le_add_left
  apply Nat.mul_le_mul_left
  apply Nat.add_le_add_left
  exact min_le_min_left _ (hH.trans (exteriorHeavy_card_le ext))

#print axioms directed_le_seedBudgetBag
end SunDistinctPowers.EightLocal.SeedChecker