import CharZeroModule

namespace SunDistinctPowers.CharZeroModule

/-- The first 2*l weights, grouped consecutively in pairs, avoid the
l forbidden sums in their given order. Unassigned suffix weights stay free. -/
inductive PairPrefix : List ℚ → List ℚ → Prop
  | nil (rest) : PairPrefix [] rest
  | cons {s ss a b rest} :
    a+b ≠ s → PairPrefix ss rest → PairPrefix (s::ss) (a::b::rest)

/-- Greedy global allocation, with precisely the final four-offset
exception handled by the three matchings of K4. -/
theorem pair_prefix_allocation (bans weights : List ℚ)
    (hn : weights.Nodup) (hlen : 2*bans.length ≤ weights.length)
    (hsize : bans ≠ [] → 3 ≤ weights.length) :
    ∃ w, w.Perm weights ∧ PairPrefix bans w := by
  induction bans generalizing weights with
  | nil =>
    exact ⟨weights, List.Perm.refl _, PairPrefix.nil _⟩
  | cons s ss ih =>
    have hmin := hsize (List.cons_ne_nil _ _)
    obtain ⟨a, b, c, rest, rfl⟩ : ∃ a b c rest, weights=a::b::c::rest := by
      cases weights with
      | nil => simp at hmin
      | cons a w =>
        cases w with
        | nil => simp at hmin
        | cons b w =>
          cases w with
          | nil => simp at hmin
          | cons c rest => exact ⟨a,b,c,rest,rfl⟩
    by_cases hsmall : (a::b::c::rest).length=4 ∧ ss ≠ []
    · have hr : rest.length=1 := by simp at hsmall; omega
      obtain ⟨d, rfl⟩ : ∃ d, rest=[d] := by
        cases rest with
        | nil => simp at hr
        | cons d rest =>
          cases rest
          · exact ⟨d,rfl⟩
          · simp at hr
      have hs : ss.length=1 := by
        have hn0 := List.length_pos_iff_ne_nil.mpr hsmall.2
        simp at hlen
        omega
      obtain ⟨t, rfl⟩ : ∃ t, ss=[t] := by
        cases ss with
        | nil => simp at hs
        | cons t ss =>
          cases ss
          · exact ⟨t,rfl⟩
          · simp at hs
      have ha := List.nodup_cons.mp hn
      have hb := List.nodup_cons.mp ha.2
      have hc := List.nodup_cons.mp hb.2
      have hab : a≠b := fun h => ha.1 (by simp [h])
      have hac : a≠c := fun h => ha.1 (by simp [h])
      have had : a≠d := fun h => ha.1 (by simp [h])
      have hbc : b≠c := fun h => hb.1 (by simp [h])
      have hbd : b≠d := fun h => hb.1 (by simp [h])
      have hcd : c≠d := fun h => hc.1 (by simp [h])
      rcases four_offsets a b c d s t hab hac had hbc hbd hcd with H|H|H
      · exact ⟨[a,b,c,d],.refl _,.cons H.1 (.cons H.2.2.2 (.nil _))⟩
      · exact ⟨[a,c,b,d],.cons _ (.swap _ _ _),.cons H.1 (.cons H.2.2.2 (.nil _))⟩
      · have hp : [a,d,b,c].Perm [a,b,c,d] := by
          exact .cons _ ((List.Perm.swap b d [c]).trans (.cons _ (.swap c d [])))
        exact ⟨[a,d,b,c],hp,.cons H.1 (.cons H.2.2.2 (.nil _))⟩
    · have hn0 (h : ss ≠ []) : 3 ≤ (c::rest).length := by
        have hp := List.length_pos_iff_ne_nil.mpr h
        simp at hlen hmin ⊢
        have hn4 : (a::b::c::rest).length ≠ 4 := fun e => hsmall ⟨e,h⟩
        simp at hn4
        omega
      have hbc : b≠c := (fun h => (List.nodup_cons.mp (List.nodup_cons.mp hn).2).1 (by simp [h]))
      rcases three_distinct_offsets_allow_pair a b c s hbc with hab|hac
      · obtain ⟨w,hp,hw⟩ := ih (c::rest)
          (List.nodup_cons.mp (List.nodup_cons.mp hn).2).2 (by simp at hlen ⊢; omega) hn0
        exact ⟨a::b::w,.cons _ (.cons _ hp),.cons hab hw⟩
      · have hp : (a::c::b::rest).Perm (a::b::c::rest) := .cons _ (.swap _ _ _)
        have hn' := hp.nodup_iff.mpr hn
        obtain ⟨w,hw,hp'⟩ := ih (b::rest)
          (List.nodup_cons.mp (List.nodup_cons.mp hn').2).2 (by simp at hlen ⊢; omega)
          (by simpa using hn0)
        exact ⟨a::c::w,(List.Perm.cons _ (List.Perm.cons _ hw)).trans hp,.cons hac hp'⟩

#print axioms pair_prefix_allocation
end SunDistinctPowers.CharZeroModule



namespace SunDistinctPowers.CharZeroModule

/-- Access the pair at position i in a certified pair prefix. -/
theorem pair_prefix_get {bans weights : List ℚ} (h : PairPrefix bans weights)
    (i : Fin bans.length)
    (h₀ : 2*i.val < weights.length) (h₁ : 2*i.val+1 < weights.length) :
    weights[2*i.val]+weights[2*i.val+1] ≠ bans[i.val] := by
  induction h with
  | nil rest => exact Fin.elim0 i
  | @cons s ss a b rest hs ht ih =>
    cases i using Fin.cases with
    | zero => simpa using hs
    | succ j =>
      have h₀' : 2*j.val < rest.length := by
        change 2*(j.val+1)<(a::b::rest).length at h₀
        simp at h₀
        omega
      have h₁' : 2*j.val+1 < rest.length := by
        change 2*(j.val+1)+1<(a::b::rest).length at h₁
        simp at h₁
        omega
      have hh := ih j h₀' h₁'
      have he₀ : 2*(j.val+1) = (2*j.val)+2 := by omega
      have he₁ : 2*(j.val+1)+1 = (2*j.val+1)+2 := by omega
      simpa only [Fin.val_succ,he₀,he₁,List.getElem_cons_succ] using hh

#print axioms pair_prefix_get
end SunDistinctPowers.CharZeroModule
