import r78_sound_fastlist

namespace SunDistinctPowers.EightLocal.R78
open scoped BigOperators

def r78_exceptBoundOK (t : Tab) (l : ScalarNode) (P : Nat) : Bool :=
  let A := l.vs.toFinset
  let q := t.m-A.card
  let b := (directedScore (r78_valPair t) A + 1)/2
  let C := r78_correction t.m
  let T := t.m*(t.m-1)
  decide (b+q*(q-1)+C+(q*P+∑ z ∈ l.ys.toFinset, (r78_cross t A z-P)) < T)

theorem r78_exceptBoundOK_sound (t : Tab) (l : ScalarNode) (P : Nat)
    (hcheck : r78_exceptBoundOK t l P = true)
    (hchecked : ∀ y < t.d, y ∉ l.vs.toFinset → P < r78_cross t l.vs.toFinset y →
      y ∈ l.ys ∨ y ∈ l.children.map Prod.fst)
    (B : Finset Nat) (hB : B.card=t.m)
    (hrange : ∀ x∈B, x < t.d) (hAB : l.vs.toFinset⊆B)
    (hlarge : 2*(t.m*(t.m-1)) ≤
      directedScore (r78_valPair t) B + 2*r78_correction t.m) :
    ∃ y∈B \ l.vs.toFinset, y ∈ l.children.map Prod.fst := by
  by_contra hn
  let A := l.vs.toFinset
  let q := t.m-A.card
  let b := (directedScore (r78_valPair t) A + 1)/2
  let C := r78_correction t.m
  let T := t.m*(t.m-1)
  have hbound : b+q*(q-1)+C+(q*P+∑ z ∈ l.ys.toFinset, (r78_cross t A z-P)) < T :=
    of_decide_eq_true hcheck
  have hq : (B\A).card=q := by rw [Finset.card_sdiff_of_subset hAB,hB]
  have hin : directedScore (r78_valPair t) A≤2*b := by dsimp [b]; omega
  have hp : ∀ y ∈ B\A, P < r78_cross t A y → y ∈ l.ys.toFinset := by
    intro y hy hpy
    have he := Finset.mem_sdiff.mp hy
    rcases hchecked y (hrange y he.1) he.2 hpy with hY|hP
    · exact List.mem_toFinset.mpr hY
    · exact (hn ⟨y,hy,hP⟩).elim
  have hcross := r78_sum_cut_le (r78_cross t A) (B\A) l.ys.toFinset P q hq.le hp
  have hout := directedScore_le (r78_valPair t) (r78_valPair_diag t) (b:=B\A) (C:=2)
    (fun i _ j _ _ => r78_valPair_le t i j)
  have hd := directedScore_union (r78_valPair t) (r78_valPair_symm t)
    (Finset.disjoint_sdiff : Disjoint A (B\A))
  rw [Finset.union_sdiff_of_subset hAB] at hd
  rw [hq] at hout
  change (∑ y ∈ B\A, ∑ a ∈ A, r78_valPair t a y) ≤ _ at hcross
  omega

def r78_exceptRange (t : Tab) (l : ScalarNode) (P lo len : Nat) : Bool :=
  (List.range' lo len).all fun y =>
    l.vs.contains y || decide (r78_crossList t l.vs.dedup y ≤ P) ||
      l.ys.contains y || (l.children.map Prod.fst).contains y

theorem r78_exceptRange_spec (t : Tab) (l : ScalarNode) (P lo len y : Nat)
    (hy : lo ≤ y ∧ y < lo+len) (h : r78_exceptRange t l P lo len = true)
    (hout : y ∉ l.vs.toFinset) (hs : P < r78_cross t l.vs.toFinset y) :
    y ∈ l.ys ∨ y ∈ l.children.map Prod.fst := by
  unfold r78_exceptRange at h
  have he : (l.vs.contains y || decide (r78_crossList t l.vs.dedup y ≤ P) ||
      l.ys.contains y || (l.children.map Prod.fst).contains y) = true :=
    List.all_eq_true.mp h y (List.mem_range'.mpr ⟨y-lo,by omega,by omega⟩)
  simp only [Bool.or_eq_true,decide_eq_true_eq,List.contains_iff_mem,r78_crossList_eq] at he
  have h0 : ¬ y ∈ l.vs := fun h => hout (List.mem_toFinset.mpr h)
  have h1 : ¬ r78_cross t l.vs.toFinset y ≤ P := not_le_of_gt hs
  tauto

theorem r78_exceptDag (t : Tab) (nodes : Array ScalarNode) (cuts : Array Nat)
    (hlocal : ∀ i < nodes.size,
      r78_exceptBoundOK t nodes[i]! cuts[i]! = true ∧
       r78_scalarLinks nodes i = true ∧
       (∀ y < t.d, y ∉ nodes[i]!.vs.toFinset →
          cuts[i]! < r78_cross t nodes[i]!.vs.toFinset y →
          y ∈ nodes[i]!.ys ∨ y ∈ nodes[i]!.children.map Prod.fst))
    (B : Finset Nat) (hB : B.card=t.m) (hrange : ∀ x∈B,x < t.d)
    (hlarge : 2*(t.m*(t.m-1)) ≤ directedScore (r78_valPair t) B + 2*r78_correction t.m)
    (i : Nat) (hi : i < nodes.size) (hsub : nodes[i]!.vs.toFinset⊆B) : False := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    obtain ⟨hl,hln,hchecked⟩ := hlocal i hi
    obtain ⟨y,hy,hyp⟩ := r78_exceptBoundOK_sound t nodes[i]! cuts[i]! hl hchecked B hB hrange hsub hlarge
    obtain ⟨z,hz,hzy⟩ := List.mem_map.mp hyp
    unfold r78_scalarLinks at hln
    have hh := List.all_eq_true.mp hln z hz
    simp only [Bool.and_eq_true,decide_eq_true_eq] at hh
    apply ih z.2 hh.1 (lt_trans hh.1 hi)
    rw [hh.2,hzy]
    exact Finset.insert_subset (Finset.mem_sdiff.mp hy).1 hsub

end SunDistinctPowers.EightLocal.R78
