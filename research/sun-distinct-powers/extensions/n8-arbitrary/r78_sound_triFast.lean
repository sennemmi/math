import r78_shard_core
import Mathlib.Data.List.Sort

namespace SunDistinctPowers.EightLocal.R78

def r78_sort3 (a b c : Nat) : List Nat :=
  if a ≤ b then
    if b ≤ c then [a,b,c]
    else if a ≤ c then [a,c,b] else [c,a,b]
  else
    if a ≤ c then [b,a,c]
    else if b ≤ c then [b,c,a] else [c,b,a]

private theorem r78_pairwise3 {a b c : Nat} (h₁ : a ≤ b) (h₂ : b ≤ c) :
    ([a,b,c] : List Nat).Pairwise (· ≤ ·) := by
  simp [List.pairwise_cons,h₁,h₂,h₁.trans h₂]

private theorem r78_sort3_pairwise (a b c : Nat) :
    (r78_sort3 a b c).Pairwise (· ≤ ·) := by
  unfold r78_sort3
  repeat' split
  all_goals apply r78_pairwise3 <;> omega

private theorem r78_sort3_perm (a b c : Nat) :
    (r78_sort3 a b c).Perm [a,b,c] := by
  unfold r78_sort3
  repeat' split
  all_goals
    apply List.perm_iff_count.mpr
    intro i
    simp [List.count_cons,Nat.add_comm,Nat.add_left_comm]

theorem r78_sort3_eq (a b c : Nat) :
    ([a,b,c] : List Nat).mergeSort = r78_sort3 a b c := by
  exact List.Perm.eq_of_pairwise' (List.pairwise_mergeSort' (· ≤ ·) [a,b,c])
    (r78_sort3_pairwise a b c) ((List.mergeSort_perm _ _).trans (r78_sort3_perm a b c).symm)

def r78_triAtFast (t : Tab) (v : List (List Nat)) (x y : Nat) : Bool :=
  let r := y*at0 t.iv x%t.d
  if x < y ∧ 0 < at0 t.sc r ∧
      at0 t.nu x * at0 t.nu r * at0 t.de y ≠ at0 t.de x * at0 t.de r * at0 t.nu y then
    [1,x,y].any (fun h =>
      let k := at0 t.iv h
      v.contains (r78_sort3 (1*k%t.d) (x*k%t.d) (y*k%t.d)))
  else true

theorem r78_triAtFast_eq (t : Tab) (v : List (List Nat)) (x y : Nat) :
    r78_triAtFast t v x y = triAt t v x y := by
  simp only [r78_triAtFast,triAt,List.map_cons,List.map_nil,r78_sort3_eq]

def r78_triBlockFast (t : Tab) (v : List (List Nat)) (lo len : Nat) : Bool :=
  let p := pos t
  ((p.drop lo).take len).all (fun x => p.all (r78_triAtFast t v x))

theorem r78_triBlockFast_eq (t : Tab) (v : List (List Nat)) (lo len : Nat) :
    r78_triBlockFast t v lo len = triBlock t v lo len := by
  have he : r78_triAtFast t v = triAt t v :=
    funext fun x => funext fun y => r78_triAtFast_eq t v x y
  simp only [r78_triBlockFast,triBlock,he]

#print axioms r78_triBlockFast_eq
end SunDistinctPowers.EightLocal.R78
