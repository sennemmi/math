import EightShortObstruction

namespace SunDistinctPowers.EightLocal
open SimpleGraph
open scoped BigOperators

private theorem r78_fan_path {V A : Type*} [CommGroup A] {G : SimpleGraph V}
    (g : V → V → A) (w : V)
    (hrev : ∀ a b, G.Adj a b → g b a = (g a b)⁻¹)
    (htri : ∀ q : G.Walk w w, q.length = 3 → walkGain g q = 1)
    {a b : V} (q : G.Walk a b)
    (hs : ∀ z, z ∈ q.support → G.Adj w z) :
    g w a * walkGain g q = g w b := by
  induction q with
  | nil => simp
  | @cons a b c hab q ih =>
    have ha : G.Adj w a := hs a (by simp [Walk.support_cons])
    have ht : ∀ z, z ∈ q.support → G.Adj w z := by
      intro z hz
      exact hs z (by simp [Walk.support_cons,hz])
    have hb : G.Adj w b := ht b (by cases q <;> simp [Walk.support_cons])
    let t : G.Walk w w := .cons ha (.cons hab (.cons hb.symm .nil))
    have h := htri t (by simp [t])
    have h' : g w a * g a b * (g w b)⁻¹ = 1 := by
      simpa [t, hrev w b hb, mul_assoc] using h
    have hstep : g w a * g a b = g w b := by
      have he := congrArg (fun x => x * g w b) h'
      simpa [mul_assoc] using he
    simpa only [walkGain_cons, ← mul_assoc, hstep] using ih ht

private theorem r78_fan_has_missing {V A : Type*} [CommGroup A] {G : SimpleGraph V}
    (g : V → V → A) (w : V)
    (hrev : ∀ a b, G.Adj a b → g b a = (g a b)⁻¹)
    {u : V} (p : G.Walk u u) (h4 : 4 ≤ p.length)
    (hbad : walkGain g p ≠ 1)
    (hmin : ∀ z (q : G.Walk z z), q.length < p.length → walkGain g q = 1) :
    ∃ z ∈ p.support, ¬ G.Adj w z := by
  classical
  by_contra! h
  have he := r78_fan_path g w hrev (fun q hq => hmin w q (by omega)) p h
  apply hbad
  exact mul_left_cancel (he.trans (mul_one _).symm)

private theorem r78_edge_budget {m l : ℕ} (G : SimpleGraph (Fin m))
    [DecidableRel G.Adj] (v : Fin l → Fin m) (hv : Function.Injective v)
    (pred succ : Fin l → Fin l)
    (hn : ∀ i j : Fin l, j ∉ ({i,pred i,succ i} : Finset (Fin l)) →
      ¬ G.Adj (v i) (v j))
    (ho : ∀ w, w ∉ Set.range v → ∃ j, ¬ G.Adj w (v j)) :
    2 * G.edgeFinset.card + l*(l-3) + 2*(m-l) ≤ m*(m-1) := by
  classical
  let exc (i : Fin l) : Finset (Fin l) := {i,pred i,succ i}
  let N := Σ i, {j : Fin l // j ∉ exc i}
  let X := {w : Fin m // w ∉ Set.range v}
  choose j hj using (fun w : X => ho w.val w.property)
  have hc (i : Fin l) : (exc i).card ≤ 3 := by
    unfold exc
    exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
      ((Finset.card_insert_le _ _).trans (by simp)))
  have hcount : l*(l-3) ≤ Fintype.card N := by
    change _ ≤ Fintype.card (Σ i, {j : Fin l // j ∉ exc i})
    rw [Fintype.card_sigma]
    calc
      l*(l-3) = ∑ _ : Fin l, (l-3) := by simp
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro i _
        rw [Fintype.card_subtype_compl (fun j : Fin l => j ∈ exc i),Fintype.card_fin]
        have hcard : Fintype.card {j : Fin l // j ∈ exc i} = (exc i).card :=
          Fintype.card_of_subtype (exc i) (fun _ => Iff.rfl)
        rw [hcard]
        have := hc i
        omega
  have hX : Fintype.card X = m-l := by
    change Fintype.card {w : Fin m // w ∉ Set.range v} = _
    rw [Fintype.card_subtype_compl (fun w => w ∈ Set.range v), Fintype.card_fin]
    congr 1
    calc
      Fintype.card {w : Fin m // w ∈ Set.range v} = Fintype.card (Fin l) :=
        Fintype.card_congr (Equiv.ofInjective v hv).symm
      _ = l := Fintype.card_fin l
  have no (w : X) (i : Fin l) : w.val ≠ v i := fun h => w.property ⟨i,h.symm⟩
  let point : N ⊕ (X ⊕ X) → Fin m × Fin m
    | .inl ⟨i,k⟩ => (v i,v k.val)
    | .inr (.inl w) => (w.val,v (j w))
    | .inr (.inr w) => (v (j w),w.val)
  have hp (z : N ⊕ (X ⊕ X)) :
      (point z).1 ≠ (point z).2 ∧ ¬ G.Adj (point z).1 (point z).2 := by
    rcases z with ⟨i,k⟩|(w|w)
    · refine ⟨?_,hn i k.val k.property⟩
      intro h
      have hk : i = k.val := hv (show v i = v k.val from h)
      exact k.property (by simp [exc, ← hk])
    · exact ⟨no w (j w),hj w⟩
    · exact ⟨(no w (j w)).symm,fun h => hj w h.symm⟩
  have hinj : Function.Injective point := by
    rintro (⟨i,k⟩|(w|w)) (⟨i',k'⟩|(w'|w')) h
    · have hi := hv (congrArg Prod.fst h)
      subst i'
      have hk : k = k' := Subtype.ext (hv (congrArg Prod.snd h))
      subst k'
      rfl
    · exact (no w' i (congrArg Prod.fst h).symm).elim
    · exact (no w' k.val (congrArg Prod.snd h).symm).elim
    · exact (no w i' (congrArg Prod.fst h)).elim
    · have hw : w = w' := Subtype.ext (congrArg Prod.fst h)
      subst w'
      rfl
    · exact (no w (j w') (congrArg Prod.fst h)).elim
    · exact (no w k'.val (congrArg Prod.snd h)).elim
    · exact (no w' (j w) (congrArg Prod.fst h).symm).elim
    · have hw : w = w' := Subtype.ext (congrArg Prod.snd h)
      subst w'
      rfl
  let S := (Finset.univ : Finset (Fin m)).offDiag
  let dst := {p : Fin m × Fin m // p ∈ S}
  let f : G.Dart ⊕ (N ⊕ (X ⊕ X)) → dst
    | .inl d => ⟨d.toProd,by simpa [S,Finset.mem_offDiag] using d.adj.ne⟩
    | .inr z => ⟨point z,by simpa [S,Finset.mem_offDiag] using (hp z).1⟩
  have hi : Function.Injective f := by
    rintro (d|z) (d'|z') h
    · congr
      exact Dart.toProd_injective (congrArg Subtype.val h)
    · have h' : d.toProd = point z' := congrArg Subtype.val h
      exact ((hp z').2 (by rw [← h']; exact d.adj)).elim
    · have h' : d'.toProd = point z := (congrArg Subtype.val h).symm
      exact ((hp z).2 (by rw [← h']; exact d'.adj)).elim
    · congr
      exact hinj (congrArg Subtype.val h)
  have hh := Fintype.card_le_of_injective f hi
  simp only [Fintype.card_sum,G.dart_card_eq_twice_card_edges,hX] at hh
  have hdst : Fintype.card dst = S.card := Fintype.card_of_subtype S (fun _ => Iff.rfl)
  rw [hdst,Finset.offDiag_card,Finset.card_univ,Fintype.card_fin,← Nat.mul_sub_one] at hh
  omega

private theorem r78_support_getVert {V : Type*} {G : SimpleGraph V}
    {a b z : V} (p : G.Walk a b) (hz : z ∈ p.support) :
    ∃ i ≤ p.length, p.getVert i = z := by
  induction p with
  | nil => exact ⟨0,by simp,by simpa [eq_comm] using hz⟩
  | @cons a b c hab p ih =>
    rcases (show z = a ∨ z ∈ p.support by simpa [Walk.support_cons] using hz) with rfl|ht
    · exact ⟨0,by omega,rfl⟩
    · obtain ⟨i,hi,he⟩ := ih ht
      refine ⟨i+1,by simpa only [Walk.length_cons] using Nat.succ_le_succ hi,?_⟩
      exact he

private theorem r78_getVert_end {V : Type*} {G : SimpleGraph V}
    {a b : V} (p : G.Walk a b) : p.getVert p.length = b := by
  induction p with
  | nil => rfl
  | cons _ _ ih => exact ih

theorem r78_shortest_cycle_edge_budget {m : ℕ} (G : SimpleGraph (Fin m)) [DecidableRel G.Adj]
    {A : Type*} [CommGroup A] (g : Fin m → Fin m → A)
    (hg : ∀ u v, G.Adj u v → g v u = (g u v)⁻¹)
    {u : Fin m} (p : G.Walk u u) (hcycle : p.IsCycle) (h4 : 4 ≤ p.length)
    (hbad : walkGain g p ≠ 1)
    (hmin : ∀ z (q : G.Walk z z), q.length < p.length → walkGain g q = 1) :
    2 * G.edgeFinset.card + p.length*(p.length-3)+2*(m-p.length) ≤ m*(m-1) := by
  let l := p.length
  let v (i : Fin l) := p.getVert i.val
  have hv : Function.Injective v := by
    intro i j hij
    have hi := i.isLt
    have hj := j.isLt
    exact Fin.ext (hcycle.getVert_injOn' (show i.val ≤ p.length-1 by omega)
      (show j.val ≤ p.length-1 by omega) hij)
  let prev (i : Fin l) : Fin l := ⟨if i.val=0 then l-1 else i.val-1, by split <;> omega⟩
  let next (i : Fin l) : Fin l := ⟨if i.val+1=l then 0 else i.val+1, by
    have := i.isLt; split <;> omega⟩
  apply r78_edge_budget G v hv prev next
  · intro i j hij h
    have hn : j ≠ i ∧ j ≠ prev i ∧ j ≠ next i := by simpa using hij
    have hne : i.val ≠ j.val := fun he => hn.1 (Fin.ext he.symm)
    have he1 : j.val ≠ (if i.val=0 then l-1 else i.val-1) :=
      fun he => hn.2.1 (Fin.ext he)
    have he2 : j.val ≠ (if i.val+1=l then 0 else i.val+1) :=
      fun he => hn.2.2 (Fin.ext he)
    have hi := i.isLt
    have hj := j.isLt
    rcases lt_or_gt_of_ne hne with ht|ht
    · exact shortest_no_chord g hg p hbad hmin
        (show i.val+1 < j.val by split at he2 <;> omega) hj
        (show j.val+1 < p.length+i.val by split at he1 <;> omega) h
    · exact shortest_no_chord g hg p hbad hmin
        (show j.val+1 < i.val by split at he1 <;> omega) hi
        (show i.val+1 < p.length+j.val by split at he2 <;> omega) h.symm
  · intro w _
    obtain ⟨z,hz,hn⟩ := r78_fan_has_missing g w hg p h4 hbad hmin
    obtain ⟨i,hi,he⟩ := r78_support_getVert p hz
    by_cases ht : i < p.length
    · exact ⟨⟨i,ht⟩,by simpa [v,he] using hn⟩
    · have hi' : i=p.length := by omega
      subst i
      have h0 : 0 < p.length := by omega
      have hz' : z=u := he.symm.trans (r78_getVert_end p)
      exact ⟨⟨0,h0⟩,by simpa [v,hz'] using hn⟩

#print axioms r78_shortest_cycle_edge_budget
end SunDistinctPowers.EightLocal
