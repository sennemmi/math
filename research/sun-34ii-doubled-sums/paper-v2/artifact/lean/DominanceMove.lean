import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Data.Finset.Order
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Lean.Elab.Tactic.Omega

/-! Discrete Robin Hood proof for integer row sums. If a Ferrers diagram
dominates the target, moving a label from a strictly larger row to a
strictly smaller one maintains every prefix inequality. -/
namespace Sun34.Dominance
open Finset
variable {k:ℕ}
def init (j:ℕ) := (univ:Finset (Fin k)).filter (fun i=>i.val<j)
def pref (a:Fin k→ℕ) (j:ℕ) := ∑ i ∈ init j, a i
def Dom (b a:Fin k→ℕ) : Prop := ∀ j:ℕ,pref a j≤pref b j
def chips (a b:Fin k→ℕ) := ∑ i, (a i-b i)
def move (b:Fin k→ℕ) (i j:Fin k) (l:Fin k) :=
  if l=i then b l-1 else if l=j then b l+1 else b l

theorem source (a b:Fin k→ℕ) (h:Dom b a) (neg:∃ j,b j<a j) :
    ∃ i j:Fin k, i<j ∧ a i<b i ∧ b j<a j ∧ ∀ l:Fin k,l<j → a l≤b l := by
  classical
  let B := univ.filter (fun j=>b j<a j)
  have ne:B.Nonempty := by obtain ⟨j,hj⟩:=neg; exact ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
  let j := B.min' ne
  have least := min'_mem B ne
  have hj : b j<a j := (mem_filter.mp least).2
  have early (l:Fin k) (hl:l<j) : a l≤b l := by
    by_contra! bad
    have mem : l∈B := mem_filter.mpr ⟨mem_univ _,bad⟩
    exact (not_le_of_gt hl) (min'_le B l mem)
  suffices ex : ∃ i:Fin k, i<j ∧ a i<b i from by
    obtain ⟨i,hi,bi⟩ := ex
    exact ⟨i,j,hi,bi,hj,early⟩
  by_contra! fail
  have allLE (l:Fin k) (hl:l.val<j.val+1) : b l≤a l := by
    rcases lt_or_eq_of_le (show l≤j from Nat.lt_succ_iff.mp hl) with hl|rfl
    · exact fail l hl
    · exact le_of_lt hj
  have small : pref b (j.val+1) < pref a (j.val+1) := Finset.sum_lt_sum
    (fun l hl=>allLE l (mem_filter.mp hl).2) ⟨j,mem_filter.mpr ⟨mem_univ _,by omega⟩,hj⟩
  exact (not_lt_of_ge (h _)) small

theorem keep (a b:Fin k→ℕ) (i j:Fin k) (ij:i<j) (ei:a i<b i) (dj:b j<a j)
    (early:∀ l:Fin k,l<j→a l≤b l) (old:Dom b a) :
    Dom (move b i j) a := by
  classical
  intro t
  by_cases hi : i∈init (k:=k) t
  · by_cases hj : j∈init (k:=k) t
    · have ineq := old t
      let S := (init (k:=k) t).erase i
      have hjS : j∈S := mem_erase.mpr ⟨ij.ne.symm,hj⟩
      have compute (f:Fin k→ℕ) : pref f t=(∑ l ∈ S.erase j,f l)+f j+f i := by
        rw [pref,←sum_erase_add _ _ hi,←sum_erase_add _ _ hjS]
      have same : (∑ l ∈ S.erase j,move b i j l)=∑ l ∈ S.erase j,b l := by
        apply sum_congr rfl
        intro l hl; have x:=mem_erase.mp hl; have y:=mem_erase.mp x.2
        simp [move,x.1,y.1]
      rw [compute (move b i j),same]
      rw [compute b] at ineq
      have ii : move b i j i=b i-1 := by simp [move]
      have jj : move b i j j=b j+1 := by simp [move,ij.ne.symm]
      rw [ii,jj]; omega
    · apply sum_le_sum
      intro l hl
      have left:= (mem_filter.mp hl).2
      have right : ¬j.val<t := fun e=>hj (mem_filter.mpr ⟨mem_univ _,e⟩)
      have leftN : l.val < t := left
      have el := early l (show l<j from (show l.val<j.val by omega))
      by_cases e:l=i
      · subst l; simp [move]; omega
      · simp [move,e]; split <;> omega
  · have hj : j∉init (k:=k) t := fun mem=>hi (mem_filter.mpr ⟨mem_univ _,lt_trans ij (mem_filter.mp mem).2⟩)
    have same : pref (move b i j) t=pref b t := by
      apply sum_congr rfl; intro l hl
      have h1:l≠i := fun e=>hi (e ▸ hl)
      have h2:l≠j := fun e=>hj (e ▸ hl)
      simp [move,h1,h2]
    rw [same]; exact old t

theorem decreases (a b:Fin k→ℕ) (i j:Fin k) (ij:i≠j) (ex:a i<b i) (de:b j<a j) :
    chips a (move b i j)<chips a b := by
  unfold chips
  apply sum_lt_sum
  · intro q _; by_cases eq:q=i
    · subst q; simp [move]; omega
    · simp [move,eq]; split <;> omega
  · refine ⟨j,mem_univ _,?_⟩; simp [move,ij.symm]; omega

#print axioms source
#print axioms keep
#print axioms decreases
end Sun34.Dominance