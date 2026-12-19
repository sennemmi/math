import EightCycleReduction

namespace SunDistinctPowers.EightLocal
open SimpleGraph
variable {V A : Type*} {G : SimpleGraph V} [CommGroup A]

theorem closed_unit_gain_bounded (g : V → V → A)
    (hg : ∀ u v, G.Adj u v → g v u = (g u v)⁻¹)
    {B : ℕ} (hs : ∀ u (p : G.Walk u u), p.length ≤ B → p.IsCycle → walkGain g p = 1) :
    ∀ u (p : G.Walk u u), p.length ≤ B → walkGain g p = 1 := by
  suffices h : ∀ n : ℕ, n ≤ B → ∀ u (p : G.Walk u u), p.length = n → walkGain g p = 1 from
    fun u p hp => h p.length hp u p rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hB u p hn
    cases p with
    | nil => simp
    | @cons _ v _ h q =>
      have hn' : q.length+1 = n := hn
      by_cases hqr : q.IsPath
      · by_cases h3 : 3 ≤ n
        · apply hs _ _ (by omega)
          exact Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨by simpa using hqr, by omega⟩
        · cases q with
          | nil => exact (G.irrefl h).elim
          | @cons _ z _ h' r =>
            have hz : r.length = 0 := by simp at hn'; omega
            have hr : r.Nil := Walk.length_eq_zero_iff.mp hz
            cases hr
            simp [hg _ _ h]
      · have hnot : ¬ Set.InjOn q.getVert {i | i ≤ q.length} :=
          fun hh => hqr ((Walk.IsPath.getVert_injOn_iff _).mp hh)
        obtain ⟨i,hi,j,hj,heq,hne⟩ : ∃ i ≤ q.length, ∃ j ≤ q.length,
            q.getVert i = q.getVert j ∧ i ≠ j := by
          simpa [Set.InjOn] using hnot
        wlog hij : i < j generalizing i j
        · exact this j hj i hi heq.symm hne.symm (by omega)
        let t := q.drop i
        have hclose : t.getVert (j-i) = q.getVert i := by
          change (q.drop i).getVert (j-i) = q.getVert i
          rw [Walk.drop_getVert, show i+(j-i)=j by omega]
          exact heq.symm
        let loop : G.Walk (q.getVert i) (q.getVert i) := (t.take (j-i)).copy rfl hclose
        let remainder : G.Walk u u := Walk.cons h ((q.take i).append ((t.drop (j-i)).copy hclose rfl))
        have hlen₁ : loop.length < n := by
          simp [loop,t,Walk.take_length,Walk.drop_length]
          omega
        have hlen₂ : remainder.length < n := by
          simp [remainder,t,Walk.take_length,Walk.drop_length]
          omega
        have hL := ih loop.length hlen₁ (by omega) _ loop rfl
        have hR := ih remainder.length hlen₂ (by omega) _ remainder rfl
        have hA := congrArg (walkGain g) (q.append_take_drop_eq i)
        have hB := congrArg (walkGain g) (t.append_take_drop_eq (j-i))
        simp only [walkGain_append] at hA hB
        simp only [loop,walkGain_copy] at hL
        simp only [remainder,walkGain_cons,walkGain_append,walkGain_copy] at hR
        rw [walkGain_cons, ← hA]
        change g u v * (walkGain g (q.take i) * walkGain g t) = 1
        rw [← hB,hL,one_mul]
        exact hR

/-- If there is an unbalanced closed walk, some shortest one is a
simple cycle; in fact there is a simple witness of minimum closed length. -/
theorem exists_shortest_bad_simple_cycle (g : V → V → A)
    (hg : ∀ u v, G.Adj u v → g v u = (g u v)⁻¹)
    (hbad : ∃ (u : V) (p : G.Walk u u), walkGain g p ≠ 1) :
    ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ walkGain g p ≠ 1 ∧
      ∀ z (q : G.Walk z z), q.length < p.length → walkGain g q = 1 := by
  classical
  let P (n : ℕ) := ∃ (u : V) (p : G.Walk u u), p.length = n ∧ walkGain g p ≠ 1
  obtain ⟨u,p,hp⟩ := hbad
  have he : ∃ n, P n := ⟨p.length,u,p,rfl,hp⟩
  obtain ⟨z,q,hq,hqbad⟩ := Nat.find_spec he
  have hex : ∃ (u : V) (r : G.Walk u u), r.IsCycle ∧ r.length ≤ Nat.find he ∧ walkGain g r ≠ 1 := by
    by_contra! hnone
    exact hqbad (closed_unit_gain_bounded g hg (by
      intro u p hlen hs
      exact hnone u p hs hlen) z q (le_of_eq hq))
  obtain ⟨y,r,hr,hlen,hrbad⟩ := hex
  refine ⟨y,r,hr,hrbad,?_⟩
  intro x s hs
  by_contra h
  have hmin := Nat.find_min' he (show P s.length from ⟨x,s,rfl,h⟩)
  omega

#print axioms closed_unit_gain_bounded
#print axioms exists_shortest_bad_simple_cycle
end SunDistinctPowers.EightLocal
