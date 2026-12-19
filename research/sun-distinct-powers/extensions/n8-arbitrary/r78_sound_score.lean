import r78_sound_budget
import EightCollisionDirected
import EightModularScore
import EightModularGain

namespace SunDistinctPowers.EightLocal.R78
open scoped BigOperators
open SimpleGraph

theorem r78_graphScore {m : Nat} (G : SimpleGraph (Fin m))
    [DecidableRel G.Adj] :
    directedScore (fun i j => if G.Adj i j then 1 else 0) Finset.univ =
      2*G.edgeFinset.card := by
  calc
    _ = ∑ i : Fin m, G.degree i := by
      unfold directedScore
      apply Finset.sum_congr rfl
      intro i _
      have hf : (Finset.univ.filter fun j => G.Adj i j) = G.neighborFinset i := by
        ext j
        simp
      rw [← Finset.sum_filter,hf]
      simp only [Finset.sum_const,nsmul_eq_mul,mul_one]
      exact G.card_neighborFinset_eq_degree i
    _ = _ := G.sum_degrees_eq_twice_card_edges

theorem r78_pair_cap {m d : Nat} (hw : m=7 ∨ m=8) (hd : 64<d)
    (hmin : 9<d.minFac) (x : Fin m → (ZMod d)ˣ)
    (T : (ZMod d)ˣ) (hT : (T : ZMod d)=2)
    [DecidableRel (doublingGraph T x).Adj] (a b : Fin m) :
    pairScore (residueCell x) a b ≤
      min 2 (pairScore (residueCell x) a b) +
      (if m=8 then 2 else 1)*(if (doublingGraph T x).Adj a b then 1 else 0) := by
  classical
  by_cases hab : a=b
  · subst b
    simp [pairScore]
  let S := (Finset.univ : Finset (Fin m × Fin m)).filter
    (fun p => p.1 ≠ p.2 ∧ residueCell x p.1 a = residueCell x p.2 b)
  have hS : pairScore (residueCell x) a b = S.card := by
    rw [pairScore,if_neg hab] <;> rfl
  by_cases hs : S.Nonempty
  · obtain ⟨⟨i,j⟩,hp⟩ := hs
    have he := (Finset.mem_filter.mp hp).2
    have hsub : S ⊆ rationalRowFibre m i j := by
      intro p hp
      have hh := (Finset.mem_filter.mp hp).2
      have hr := ratios_equal (by omega : m≤8) hd hmin x he.2 hh.2
      have hpos (u : Fin m) : (0:ℚ) < (weight u : ℚ) := by unfold weight; positivity
      have heq := (div_eq_div_iff (hpos j).ne' (hpos p.2).ne').mp hr
      have hc : (weight p.1)*(weight j) = (weight i)*(weight p.2) := by
        exact_mod_cast heq.symm
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh.1,hc⟩
    have hm6 : 6 ≤ m := by omega
    have hm8 : m ≤ 8 := by omega
    have hF := (Finset.card_le_card hsub).trans (rationalRowFibre_le hm6 hm8 i j he.1)
    by_cases hD : doublingRows i j
    · have hD' : (doublingGraph T x).Adj a b := by
        have hpos (u : Fin m) : 0 < weight u := by unfold weight; omega
        have hlt (u : Fin m) : weight u < d.minFac := by
          have := u.isLt
          unfold weight
          omega
        let W (u : Fin m) := ZMod.unitOfCoprime (weight u)
          (by exact (Nat.coprime_of_lt_minFac (hpos u).ne' (hlt u)).symm)
        have hW (u : Fin m) : (W u : ZMod d) = ((u.val+1 : Nat) : ZMod d) :=
          ZMod.coe_unitOfCoprime _ _
        have he' : W i * x a = W j * x b := Units.val_injective (by
          simpa [residueCell,hW] using he.2)
        refine ⟨hab,?_⟩
        rcases hD with hi|hj
        · left
          have hh : W i = W j*T := by
            apply Units.val_injective
            rw [Units.val_mul,hW,hW,hT,hi,Nat.cast_mul]
            ring
          rw [hh,mul_assoc] at he'
          exact (mul_left_cancel he').symm
        · right
          have hh : W j = W i*T := by
            apply Units.val_injective
            rw [Units.val_mul,hW,hW,hT,hj,Nat.cast_mul]
            ring
          rw [hh,mul_assoc] at he'
          exact mul_left_cancel he'
      rw [hS,if_pos hD']
      rcases hw with rfl|rfl <;> simp [hD] at hF ⊢ <;> omega
    · have hle : S.card ≤ 2 := by simpa [hD] using hF
      rw [hS,min_eq_right hle]
      omega
  · have he : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
    rw [hS,he,Finset.card_empty]
    exact Nat.zero_le _

theorem r78_capped_score {m d : Nat} (hw : m=7 ∨ m=8) (hd : 64<d)
    (hmin : 9<d.minFac) (x : Fin m → (ZMod d)ˣ) (hx : Function.Injective x)
    (T : (ZMod d)ˣ) (hT : (T : ZMod d)=2)
    [DecidableRel (doublingGraph T x).Adj]
    (hD5 : m=8 → (doublingGraph T x).edgeFinset.card ≤ 5) :
    2*(collisionEvents (residueCell x)).card ≤
      directedScore (fun i j => min 2 (pairScore (residueCell x) i j)) Finset.univ +
        2*(if m=7 then 7 else 10) := by
  rw [twice_event_card_eq_directed]
  have hle : directedScore (pairScore (residueCell x)) Finset.univ ≤
      directedScore (fun a b => min 2 (pairScore (residueCell x) a b) +
        (if m=8 then 2 else 1)*(if (doublingGraph T x).Adj a b then 1 else 0)) Finset.univ := by
    unfold directedScore
    exact Finset.sum_le_sum (fun a _ =>
      Finset.sum_le_sum (fun b _ => r78_pair_cap hw hd hmin x T hT a b))
  rw [r78_directed_add,r78_graphScore] at hle
  have hD7 := doubling_card_le T x hx
  rcases hw with rfl|rfl
  · norm_num at hle ⊢
    omega
  · have h := hD5 rfl
    norm_num at hle ⊢
    omega

end SunDistinctPowers.EightLocal.R78
