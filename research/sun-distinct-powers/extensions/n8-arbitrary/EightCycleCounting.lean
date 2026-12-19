import EightCycleReduction
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

namespace SunDistinctPowers.EightLocal
open SimpleGraph
open scoped BigOperators

/-- The number of graph darts plus the number of ordered missing pairs
inside a chordless cycle is at most all ordered pairs of distinct vertices. -/
theorem edge_bound_of_three_per_vertex {m l : ℕ} (G : SimpleGraph (Fin m))
    [DecidableRel G.Adj] (v : Fin l → Fin m) (hv : Function.Injective v)
    (pred succ : Fin l → Fin l)
    (hn : ∀ i j : Fin l, j ∉ ({i,pred i,succ i} : Finset (Fin l)) →
      ¬ G.Adj (v i) (v j)) :
    2 * G.edgeFinset.card + l*(l-3) ≤ m*(m-1) := by
  classical
  let exc (i : Fin l) : Finset (Fin l) := {i,pred i,succ i}
  let N := Σ i, {j : Fin l // j ∉ exc i}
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
  let S := (Finset.univ : Finset (Fin m)).offDiag
  let dst := {p : Fin m × Fin m // p ∈ S}
  let f : G.Dart ⊕ N → dst
    | .inl d => ⟨d.toProd,by simpa [S,Finset.mem_offDiag] using d.adj.ne⟩
    | .inr ⟨i,j⟩ => ⟨(v i,v j.val),by
        have hne : (j : Fin l) ≠ i := fun he => j.property (by simp [exc,he])
        simpa [S,Finset.mem_offDiag] using (fun he => hne (hv he).symm : v i ≠ v j.val)⟩
  have hi : Function.Injective f := by
    rintro (d|⟨i,j⟩) (d'|⟨i',j'⟩) h
    · congr
      exact Dart.toProd_injective (congrArg Subtype.val h)
    · have h' : d.toProd = (v i',v j'.val) := congrArg Subtype.val h
      exact (hn i' j'.val j'.property (by
        change G.Adj (v i',v j'.val).1 (v i',v j'.val).2
        rw [← h']
        exact d.adj)).elim
    · have h' : d'.toProd = (v i,v j.val) := (congrArg Subtype.val h).symm
      exact (hn i j.val j.property (by
        change G.Adj (v i,v j.val).1 (v i,v j.val).2
        rw [← h']
        exact d'.adj)).elim
    · have he : (v i,v j.val) = (v i',v j'.val) := congrArg Subtype.val h
      have hi : i = i' := hv (congrArg Prod.fst he)
      subst i'
      have hj : j = j' := Subtype.ext (hv (congrArg Prod.snd he))
      subst j'
      rfl
  have hh := Fintype.card_le_of_injective f hi
  rw [Fintype.card_sum,G.dart_card_eq_twice_card_edges] at hh
  have hdst : Fintype.card dst = S.card := Fintype.card_of_subtype S (fun _ => Iff.rfl)
  rw [hdst,Finset.offDiag_card,Finset.card_univ,Fintype.card_fin,← Nat.mul_sub_one] at hh
  omega

/-- The shortest nonunit cycle yields the exact missing-edge budget
used in the numerical score threshold. The inequality counts ordered
missing pairs, so it has no division or parity premise. -/
theorem shortest_cycle_edge_budget {m : ℕ} (G : SimpleGraph (Fin m)) [DecidableRel G.Adj]
    {A : Type*} [CommGroup A] (g : Fin m → Fin m → A)
    (hg : ∀ u v, G.Adj u v → g v u = (g u v)⁻¹)
    {u : Fin m} (p : G.Walk u u) (hcycle : p.IsCycle) (hbad : walkGain g p ≠ 1)
    (hmin : ∀ z (q : G.Walk z z), q.length < p.length → walkGain g q = 1) :
    2 * G.edgeFinset.card + p.length*(p.length-3) ≤ m*(m-1) := by
  let l := p.length
  have hl : 3 ≤ l := hcycle.three_le_length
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
  apply edge_bound_of_three_per_vertex G v hv prev next
  intro i j hij h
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

/-- The distinguished doubling-edge graph has maximum degree two.
Charging at most two per ordinary edge and one extra per doubling
edge gives the three numerical thresholds for a shortest bad cycle. -/
theorem shortest_cycle_scores {m : ℕ} (G D : SimpleGraph (Fin m))
    [DecidableRel G.Adj] [DecidableRel D.Adj] {A : Type*} [CommGroup A]
    (g : Fin m → Fin m → A) (hg : ∀ u v, G.Adj u v → g v u = (g u v)⁻¹)
    {u : Fin m} (p : G.Walk u u) (hc : p.IsCycle) (hb : walkGain g p ≠ 1)
    (hmin : ∀ z (q : G.Walk z z), q.length < p.length → walkGain g q = 1)
    (hdeg : ∀ i, D.degree i ≤ 2) {s : ℕ}
    (hs : s ≤ 2*G.edgeFinset.card + D.edgeFinset.card) :
    ((m=6 ∧ 5≤p.length) → s≤26 ∧ s<30) ∧
    ((m=7 ∧ 5≤p.length) → s≤39 ∧ s<42) ∧
    ((m=8 ∧ 6≤p.length) → s≤54 ∧ s<56) := by
  have hh : (∑ i, D.degree i) ≤ ∑ _ : Fin m, (2 : ℕ) :=
    Finset.sum_le_sum (fun i _ => hdeg i)
  rw [D.sum_degrees_eq_twice_card_edges] at hh
  simp only [Finset.sum_const, Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
  change 2 * D.edgeFinset.card ≤ m * 2 at hh
  have hD : D.edgeFinset.card ≤ m := by omega
  exact long_cycle_score (shortest_cycle_edge_budget G g hg p hc hb hmin) (by omega)

#print axioms shortest_cycle_scores
#print axioms edge_bound_of_three_per_vertex
#print axioms shortest_cycle_edge_budget
end SunDistinctPowers.EightLocal
