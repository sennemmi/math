import r78_sound_scalar_core

namespace SunDistinctPowers.EightLocal.R78
open scoped BigOperators

def r78_fastLeaf (t : Tab) (l : ScalarNode) (P : Nat) : Bool :=
  let A := l.vs.toFinset
  let q := t.m-A.card
  let b := (directedScore (r78_valPair t) A + 1)/2
  let C := r78_correction t.m
  let T := t.m*(t.m-1)
  (q == 0 || r78_coverOK t l) &&
    decide (b+q*(q-1)+C+(q*P+∑ z ∈ l.ys.toFinset, (r78_cross t A z-P)) < T)

theorem r78_fastLeaf_sound (t : Tab) (l : ScalarNode) (P : Nat)
    (hcheck : r78_fastLeaf t l P = true) (B : Finset Nat) (hB : B.card=t.m)
    (hrange : ∀ x∈B, x < t.d) (hAB : l.vs.toFinset⊆B)
    (hlarge : 2*(t.m*(t.m-1)) ≤
      directedScore (r78_valPair t) B + 2*r78_correction t.m) : False := by
  let A := l.vs.toFinset
  let q := t.m-A.card
  let b := (directedScore (r78_valPair t) A + 1)/2
  let C := r78_correction t.m
  let T := t.m*(t.m-1)
  have h : ((q == 0 || r78_coverOK t l) &&
    decide (b+q*(q-1)+C+(q*P+∑ z ∈ l.ys.toFinset, (r78_cross t A z-P)) < T)) = true := hcheck
  simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at h
  obtain ⟨hcover,hbound⟩ := h
  have hq : (B\A).card=q := by rw [Finset.card_sdiff_of_subset hAB,hB]
  have hin : directedScore (r78_valPair t) A≤2*b := by dsimp [b]; omega
  have hp : ∀ y ∈ B\A, P < r78_cross t A y → y ∈ l.ys.toFinset := by
    intro y hy hp
    rcases hcover with hz|hh
    · have he : B\A=∅ := Finset.card_eq_zero.mp (hq.trans hz)
      rw [he] at hy
      exact (Finset.notMem_empty _ hy).elim
    · unfold r78_coverOK at hh
      apply List.mem_toFinset.mpr
      exact (of_decide_eq_true
        (List.all_eq_true.mp hh y (List.mem_range.mpr (hrange y (Finset.mem_sdiff.mp hy).1))))
          (Finset.mem_sdiff.mp hy).2 (lt_of_le_of_lt (Nat.zero_le P) hp)
  have hcross := r78_sum_cut_le (r78_cross t A) (B\A) l.ys.toFinset P q hq.le hp
  have hout := directedScore_le (r78_valPair t) (r78_valPair_diag t) (b:=B\A) (C:=2)
    (fun i _ j _ _ => r78_valPair_le t i j)
  have hd := directedScore_union (r78_valPair t) (r78_valPair_symm t)
    (Finset.disjoint_sdiff : Disjoint A (B\A))
  rw [Finset.union_sdiff_of_subset hAB] at hd
  rw [hq] at hout
  change (∑ y ∈ B\A, ∑ a ∈ A, r78_valPair t a y) ≤ _ at hcross
  omega

def r78_hybridBlock (t : Tab) (nodes : Array ScalarNode) (cuts : Array Nat)
    (lo len : Nat) : Bool :=
  (List.range' lo len).all fun i => decide (i < nodes.size) &&
    (if nodes[i]!.children.isEmpty then r78_fastLeaf t nodes[i]! cuts[i]!
      else r78_scalarLocalOK t nodes[i]!) &&
    r78_scalarLinks nodes i

theorem r78_hybridBlock_spec (t : Tab) (nodes : Array ScalarNode) (cuts : Array Nat)
    (lo len i : Nat) (hi : lo ≤ i ∧ i < lo+len) (hok : r78_hybridBlock t nodes cuts lo len = true) :
    i < nodes.size ∧
    (r78_fastLeaf t nodes[i]! cuts[i]! = true ∨ r78_scalarLocalOK t nodes[i]! = true) ∧
    r78_scalarLinks nodes i = true := by
  unfold r78_hybridBlock at hok
  have he := List.all_eq_true.mp hok i (List.mem_range'.mpr ⟨i-lo,by omega,by omega⟩)
  simp only [Bool.and_eq_true,decide_eq_true_eq] at he
  split at he <;> tauto

theorem r78_hybridDag (t : Tab) (nodes : Array ScalarNode) (cuts : Array Nat)
    (hlocal : ∀ i < nodes.size,
      (r78_fastLeaf t nodes[i]! cuts[i]! = true ∨ r78_scalarLocalOK t nodes[i]! = true) ∧
       r78_scalarLinks nodes i = true)
    (B : Finset Nat) (hB : B.card=t.m) (hrange : ∀ x∈B,x < t.d)
    (hlarge : 2*(t.m*(t.m-1)) ≤ directedScore (r78_valPair t) B + 2*r78_correction t.m)
    (i : Nat) (hi : i < nodes.size) (hsub : nodes[i]!.vs.toFinset⊆B) : False := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    obtain ⟨hh,hln⟩ := hlocal i hi
    rcases hh with hl|hl
    · exact r78_fastLeaf_sound t nodes[i]! cuts[i]! hl B hB hrange hsub hlarge
    · obtain ⟨y,hy,hyp⟩ := r78_scalar_node t nodes[i]! hl B hB hrange hsub hlarge
      obtain ⟨z,hz,hzy⟩ := List.mem_map.mp hyp
      unfold r78_scalarLinks at hln
      have hh := List.all_eq_true.mp hln z hz
      simp only [Bool.and_eq_true,decide_eq_true_eq] at hh
      apply ih z.2 hh.1 (lt_trans hh.1 hi)
      rw [hh.2,hzy]
      exact Finset.insert_subset (Finset.mem_sdiff.mp hy).1 hsub

end SunDistinctPowers.EightLocal.R78
