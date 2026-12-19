import EightCollisionUnion
import EightCycleCounting

namespace SunDistinctPowers.EightLocal
open SimpleGraph
open scoped BigOperators

/-- Each undirected edge has exactly one endpoint ordering. -/
theorem card_ordered_graph_edges {m : ℕ} (G : SimpleGraph (Fin m)) [DecidableRel G.Adj] :
    ((Finset.univ : Finset (Fin m × Fin m)).filter
      (fun p => p.1 < p.2 ∧ G.Adj p.1 p.2)).card = G.edgeFinset.card := by
  classical
  let leted := (Finset.univ : Finset (Fin m × Fin m)).filter
    (fun p => p.1 < p.2 ∧ G.Adj p.1 p.2)
  change leted.card = G.edgeFinset.card
  let f (p : Fin m × Fin m) : Sym2 (Fin m) := s(p.1,p.2)
  have hinj : Set.InjOn f leted := by
    intro a ha b hb h
    have hA := (Finset.mem_filter.mp ha).2.1
    have hB := (Finset.mem_filter.mp hb).2.1
    rcases Sym2.eq_iff.mp h with hh|hh
    · exact Prod.ext hh.1 hh.2
    · have : a.2 < a.1 := by rw [hh.1,hh.2]; exact hB
      exact (lt_asymm hA this).elim
  have he : leted.image f = G.edgeFinset := by
    ext e
    refine Sym2.ind ?_ e
    intro a b
    constructor
    · intro h
      obtain ⟨c,hc,he⟩ := Finset.mem_image.mp h
      rw [← he,SimpleGraph.mem_edgeFinset]
      exact (Finset.mem_filter.mp hc).2.2
    · intro h
      have ha : G.Adj a b := SimpleGraph.mem_edgeFinset.mp h
      rcases lt_or_gt_of_ne ha.ne with ht|ht
      · exact Finset.mem_image.mpr ⟨(a,b),Finset.mem_filter.mpr ⟨Finset.mem_univ _,ht,ha⟩,rfl⟩
      · exact Finset.mem_image.mpr ⟨(b,a),Finset.mem_filter.mpr ⟨Finset.mem_univ _,ht,ha.symm⟩,
          Sym2.eq_iff.mpr (Or.inr ⟨rfl,rfl⟩)⟩
  rw [← he, Finset.card_image_of_injOn hinj]

/-- Sum a pointwise bound on the number of row representations over
ordered column pairs. `B` records the exceptional ratio with extra
multiplicity; an exceptional pair need not be an edge to make this
upper bound valid. -/
theorem event_bound_from_fibres {m : ℕ} {R : Type*} [DecidableEq R]
    (M : Fin m → Fin m → R) (G B : SimpleGraph (Fin m))
    [DecidableRel G.Adj] [DecidableRel B.Adj] (bonus : ℕ)
    (h : ∀ a b : Fin m, a < b →
      ((Finset.univ : Finset (Fin m × Fin m)).filter
        (fun p => p.1 ≠ p.2 ∧ M p.1 a = M p.2 b)).card ≤
        (if G.Adj a b then 2 else 0)+(if B.Adj a b then bonus else 0)) :
    (collisionEvents M).card ≤ 2*G.edgeFinset.card + bonus*B.edgeFinset.card := by
  classical
  let pairs := (Finset.univ : Finset (Fin m × Fin m)).filter (fun p => p.1 < p.2)
  let E := collisionEvents M
  let f (e : CollisionEvent m) := e.2.2
  have hmem : ∀ e ∈ E, f e ∈ pairs := by
    intro e he
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp he).2.2.1⟩
  rw [Finset.card_eq_sum_card_fiberwise (f:=f) hmem]
  have hf (p : Fin m × Fin m) (hp : p ∈ pairs) :
      (E.filter (fun e => f e = p)).card ≤
        ((Finset.univ : Finset (Fin m × Fin m)).filter
          (fun q => q.1 ≠ q.2 ∧ M q.1 p.1 = M q.2 p.2)).card := by
    apply Finset.card_le_card_of_injOn (fun e : CollisionEvent m => (e.1,e.2.1))
    · intro e he
      obtain ⟨he,hh⟩ := Finset.mem_filter.mp he
      have hj := (Finset.mem_filter.mp he).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj.1,by simpa [← hh,f] using hj.2.2⟩
    · rintro ⟨i,j,a,b⟩ h₁ ⟨k,l,c,d⟩ h₂ he
      change (i,j) = (k,l) at he
      cases he
      have he' : (a,b) = (c,d) := ((Finset.mem_filter.mp h₁).2).trans ((Finset.mem_filter.mp h₂).2).symm
      cases he'
      rfl
  calc
    _ ≤ ∑ p ∈ pairs, ((if G.Adj p.1 p.2 then 2 else 0)+(if B.Adj p.1 p.2 then bonus else 0)) :=
      Finset.sum_le_sum (fun p hp => (hf p hp).trans (h _ _ (Finset.mem_filter.mp hp).2))
    _ = _ := by
      rw [Finset.sum_add_distrib,← Finset.sum_filter,← Finset.sum_filter]
      simp only [pairs,Finset.filter_filter,Finset.sum_const,nsmul_eq_mul]
      rw [card_ordered_graph_edges G,card_ordered_graph_edges B]
      ac_rfl

/-- Exact degree-two bonus bookkeeping. The 8-slot doubling class has
four representations, so it contributes two above the usual bound. -/
theorem long_cycle_score_weighted {m l e b s : ℕ}
    (he : 2*e + l*(l-3) ≤ m*(m-1)) (hb : b ≤ m) :
    ((m=6 ∧ 5≤l ∧ s≤2*e+b) → s≤26 ∧ s<30) ∧
    ((m=7 ∧ 5≤l ∧ s≤2*e+b) → s≤39 ∧ s<42) ∧
    ((m=8 ∧ 6≤l ∧ s≤2*e+2*b) → s≤54 ∧ s<56) := by
  have h5 (hl : 5 ≤ l) : 10 ≤ l*(l-3) := Nat.mul_le_mul hl (show 2 ≤ l-3 by omega)
  have h6 (hl : 6 ≤ l) : 18 ≤ l*(l-3) := Nat.mul_le_mul hl (show 3 ≤ l-3 by omega)
  refine ⟨?_,?_,?_⟩ <;> rintro ⟨rfl,hl,hs⟩
  · have := h5 hl; omega
  · have := h5 hl; omega
  · have := h6 hl; omega

#print axioms event_bound_from_fibres
#print axioms long_cycle_score_weighted
end SunDistinctPowers.EightLocal
