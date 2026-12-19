import r78_sound_norank
import Mathlib.Data.List.Dedup

namespace SunDistinctPowers.EightLocal.R78
open scoped BigOperators

def r78_crossList (t : Tab) (xs : List Nat) (y : Nat) : Nat :=
  (xs.map fun a => r78_valPair t a y).sum

theorem r78_sum_list_eq (f : Nat → Nat) (xs : List Nat) (hn : xs.Nodup) :
    (xs.map f).sum = ∑ x ∈ xs.toFinset, f x := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [List.nodup_cons] at hn
    simp only [List.toFinset_cons,List.map_cons,List.sum_cons]
    rw [Finset.sum_insert (by simpa using hn.1),ih hn.2]

theorem r78_dedup_to_finset (xs : List Nat) :
    xs.dedup.toFinset = xs.toFinset := by
  ext x
  simp only [List.mem_toFinset,List.mem_dedup]

theorem r78_crossList_eq (t : Tab) (xs : List Nat) (y : Nat) :
    r78_crossList t xs.dedup y = r78_cross t xs.toFinset y := by
  simpa only [r78_crossList,r78_cross,r78_dedup_to_finset] using
    r78_sum_list_eq (fun a => r78_valPair t a y) xs.dedup (List.nodup_dedup xs)

def r78_pairList (t : Tab) (xs : List Nat) : Nat :=
  (xs.map fun i => (xs.map fun j => r78_valPair t i j).sum).sum

private theorem r78_pairList_eq (t : Tab) (xs : List Nat) :
    r78_pairList t xs.dedup = directedScore (r78_valPair t) xs.toFinset := by
  unfold r78_pairList directedScore
  rw [r78_sum_list_eq _ _ (List.nodup_dedup _),r78_dedup_to_finset]
  apply Finset.sum_congr rfl
  intro i _
  rw [r78_sum_list_eq _ _ (List.nodup_dedup _),r78_dedup_to_finset]

def r78_remList (l : ScalarNode) : List Nat :=
  (l.ys.filter fun y => !(l.children.map Prod.fst).contains y).dedup

private theorem r78_remList_eq (l : ScalarNode) :
    (r78_remList l).toFinset = l.ys.toFinset \ (l.children.map Prod.fst).toFinset := by
  ext y
  simp [r78_remList,List.contains_iff_mem]

def r78_coverListOK (t : Tab) (l : ScalarNode) : Bool :=
  let xs := l.vs.dedup
  (List.range t.d).all fun y =>
    decide (y ∉ l.vs → 0 < r78_crossList t xs y → y ∈ l.ys)

theorem r78_coverListOK_eq (t : Tab) (l : ScalarNode) :
    r78_coverListOK t l = r78_coverOK t l := by
  simp only [r78_coverListOK,r78_coverOK,List.mem_toFinset,r78_crossList_eq]

def r78_fastListOK (t : Tab) (l : ScalarNode) (P : Nat) : Bool :=
  let xs := l.vs.dedup
  let q := t.m-xs.length
  let b := (r78_pairList t xs+1)/2
  let C := r78_correction t.m
  let T := t.m*(t.m-1)
  (q==0 || r78_coverListOK t l) &&
    decide (b+q*(q-1)+C+(q*P+((r78_remList l).map fun z => r78_crossList t xs z-P).sum) < T)

theorem r78_fastListOK_eq (t : Tab) (l : ScalarNode) (P : Nat) :
    r78_fastListOK t l P = r78_coverSetOK t l P := by
  have hs : l.vs.dedup.length = l.vs.toFinset.card := by
    rw [← List.toFinset_card_of_nodup (List.nodup_dedup _),r78_dedup_to_finset]
  unfold r78_fastListOK r78_coverSetOK
  simp only [hs,r78_pairList_eq,r78_coverListOK_eq,r78_crossList_eq]
  have hn : (r78_remList l).Nodup := by
    unfold r78_remList
    exact List.nodup_dedup _
  rw [r78_sum_list_eq _ _ hn,r78_remList_eq]

def r78_fastCoverBlock (t : Tab) (nodes : Array ScalarNode) (cuts : Array Nat)
    (lo len : Nat) : Bool :=
  (List.range' lo len).all fun i =>
    decide (i<nodes.size) && r78_fastListOK t nodes[i]! cuts[i]! && r78_scalarLinks nodes i

theorem r78_fastCoverBlock_eq (t : Tab) (nodes : Array ScalarNode) (cuts : Array Nat)
    (lo len : Nat) :
    r78_fastCoverBlock t nodes cuts lo len = r78_coverBlock t nodes cuts lo len := by
  simp only [r78_fastCoverBlock,r78_coverBlock,r78_fastListOK_eq]

#print axioms r78_fastCoverBlock_eq
end SunDistinctPowers.EightLocal.R78
