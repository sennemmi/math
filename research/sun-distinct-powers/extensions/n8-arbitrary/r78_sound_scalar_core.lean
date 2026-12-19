import r78_sound_local

namespace SunDistinctPowers.EightLocal.R78
open scoped BigOperators

def r78_valPair (t : Tab) (a b : Nat) : Nat :=
  if a=b then 0 else
    min 2 (at0 t.sc ((max a b)*at0 t.iv (min a b)%t.d))

theorem r78_valPair_symm (t : Tab) (a b : Nat) :
    r78_valPair t a b = r78_valPair t b a := by
  simp [r78_valPair,eq_comm,min_comm,max_comm]

theorem r78_valPair_diag (t : Tab) (a : Nat) : r78_valPair t a a = 0 := by
  simp [r78_valPair]

theorem r78_valPair_le (t : Tab) (a b : Nat) : r78_valPair t a b ≤ 2 := by
  unfold r78_valPair
  split
  · omega
  · exact min_le_left _ _

def r78_ivOK (t : Tab) : Bool :=
  (List.range t.d).all fun a =>
    decide (Nat.Coprime a t.d → a*at0 t.iv a%t.d=1)

theorem r78_iv_spec (t : Tab) (ht : r78_ivOK t = true) {a : Nat}
    (h : a < t.d) (hc : Nat.Coprime a t.d) :
    a*at0 t.iv a%t.d=1 := by
  unfold r78_ivOK at ht
  exact (of_decide_eq_true (List.all_eq_true.mp ht a (List.mem_range.mpr h))) hc

structure ScalarNode where
  vs : List Nat
  ys : List Nat
  ps : List Nat
  children : List (Nat × Nat)
deriving Inhabited

def r78_correction (m : Nat) : Nat := if m=7 then 7 else 10

def r78_cross (t : Tab) (A : Finset Nat) (y : Nat) : Nat :=
  ∑ a ∈ A, r78_valPair t a y

def r78_coverOK (t : Tab) (l : ScalarNode) : Bool :=
  let A:=l.vs.toFinset
  (List.range t.d).all fun y =>
    decide (y∉A → 0 < r78_cross t A y → y∈l.ys)

def r78_scalarLocalOK (t : Tab) (l : ScalarNode) : Bool :=
  let A:=l.vs.toFinset
  let q:=t.m-A.card
  let b:=(directedScore (r78_valPair t) A + 1)/2
  let C:=r78_correction t.m
  let T:=t.m*(t.m-1)
  decide (b+q*(q-1)+C < T) &&
  (q==0 || r78_coverOK t l) &&
  r78_suffixOK (r78_cross t A) (b+q*(q-1)+C) q T (l.children.map Prod.fst) l.ys l.ps

theorem r78_scalar_node (t : Tab) (l : ScalarNode)
    (hcheck : r78_scalarLocalOK t l=true) (B : Finset Nat)
    (hB : B.card=t.m) (hrange : ∀ x∈B, x < t.d) (hAB : l.vs.toFinset⊆B)
    (hlarge : 2*(t.m*(t.m-1)) ≤
      directedScore (r78_valPair t) B + 2*r78_correction t.m) :
    ∃ y ∈ B \ l.vs.toFinset, y∈l.children.map Prod.fst := by
  let A:=l.vs.toFinset
  let q:=t.m-A.card
  let b:=(directedScore (r78_valPair t) A + 1)/2
  let C:=r78_correction t.m
  let T:=t.m*(t.m-1)
  have h : (decide (b+q*(q-1)+C < T) &&
      (q==0 || r78_coverOK t l) &&
      r78_suffixOK (r78_cross t A) (b+q*(q-1)+C) q T
        (l.children.map Prod.fst) l.ys l.ps) = true := hcheck
  simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at h
  have hbase : b+q*(q-1)+C < T := by tauto
  have hcover : q=0 ∨ r78_coverOK t l = true := by tauto
  have hsuf : r78_suffixOK (r78_cross t A) (b+q*(q-1)+C) q T
      (l.children.map Prod.fst) l.ys l.ps = true := by tauto
  have hq : (B\A).card=q := by rw [Finset.card_sdiff_of_subset hAB,hB]
  have hin : directedScore (r78_valPair t) A≤2*b := by dsimp [b]; omega
  apply r78_local_step (r78_valPair t) (r78_valPair_symm t)
    (r78_valPair_diag t) (r78_valPair_le t) hAB b C q T hq hin hlarge hbase
      l.ys (l.children.map Prod.fst) l.ps _ hsuf
  intro y hy hp
  rcases hcover with hz|hh
  · have he : B\A=∅ := Finset.card_eq_zero.mp (hq.trans hz)
    have hmem : y ∈ B \ A := hy
    rw [he] at hmem
    exact (Finset.notMem_empty _ hmem).elim
  · unfold r78_coverOK at hh
    exact (of_decide_eq_true
      (List.all_eq_true.mp hh y (List.mem_range.mpr (hrange y (Finset.mem_sdiff.mp hy).1))))
        (Finset.mem_sdiff.mp hy).2 hp

def r78_scalarLinks (nodes : Array ScalarNode) (i : Nat) : Bool :=
  nodes[i]!.children.all fun z =>
    (decide (z.2 < i) && decide
      (nodes[z.2]!.vs.toFinset = insert z.1 nodes[i]!.vs.toFinset))

def r78_scalarBlock (t : Tab) (nodes : Array ScalarNode) (lo len : Nat) : Bool :=
  (List.range' lo len).all fun i =>
    decide (i < nodes.size) && r78_scalarLocalOK t nodes[i]! && r78_scalarLinks nodes i

theorem r78_scalarBlock_spec (t : Tab) (nodes : Array ScalarNode) (lo len i : Nat)
    (hi : lo ≤ i ∧ i < lo+len) (hok : r78_scalarBlock t nodes lo len = true) :
    i < nodes.size ∧ r78_scalarLocalOK t nodes[i]! = true ∧ r78_scalarLinks nodes i = true := by
  unfold r78_scalarBlock at hok
  have he := List.all_eq_true.mp hok i (List.mem_range'.mpr ⟨i-lo,by omega,by omega⟩)
  simp only [Bool.and_eq_true,decide_eq_true_eq] at he
  tauto

theorem r78_scalarDag (t : Tab) (nodes : Array ScalarNode)
    (hlocal : ∀ i < nodes.size, r78_scalarLocalOK t nodes[i]! = true ∧ r78_scalarLinks nodes i = true)
    (B : Finset Nat) (hB : B.card=t.m) (hrange : ∀ x∈B,x < t.d)
    (hlarge : 2*(t.m*(t.m-1)) ≤ directedScore (r78_valPair t) B + 2*r78_correction t.m)
    (i : Nat) (hi : i < nodes.size) (hsub : nodes[i]!.vs.toFinset⊆B) : False := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    obtain ⟨hl,hln⟩ := hlocal i hi
    obtain ⟨y,hy,hyp⟩ := r78_scalar_node t nodes[i]! hl B hB hrange hsub hlarge
    obtain ⟨z,hz,hzy⟩ := List.mem_map.mp hyp
    unfold r78_scalarLinks at hln
    have hl := List.all_eq_true.mp hln z hz
    simp only [Bool.and_eq_true,decide_eq_true_eq] at hl
    apply ih z.2 hl.1 (lt_trans hl.1 hi)
    rw [hl.2,hzy]
    exact Finset.insert_subset (Finset.mem_sdiff.mp hy).1 hsub

end SunDistinctPowers.EightLocal.R78
