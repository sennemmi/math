import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Sort
import Mathlib.Data.List.OfFn
import Mathlib.Logic.Equiv.Basic

/-! Turn a multiset allocation of colours into a permutation of the original
labels, even in the presence of repeated colours. No choice of an arbitrary
representative is counted as a transversal. -/
namespace Sun34.ListQuota
open List
theorem count_fib {α : Type*} [DecidableEq α] (xs : List α) (a : α) :
    Fintype.card {i : Fin xs.length // xs.get i = a} = xs.count a := by
  rw [Fintype.card_subtype]
  exact Fin.card_filter_univ_eq_vector_get_eq_count a (⟨xs,rfl⟩ : List.Vector α xs.length)

theorem reindex {α : Type*} {xs ys : List α} (h : xs.Perm ys) :
    ∃ e : Fin xs.length ≃ Fin ys.length, ∀ i, ys.get (e i)=xs.get i := by
  classical
  let f (a : α) : {i : Fin xs.length // xs.get i=a} ≃ {j : Fin ys.length // ys.get j=a} :=
    Fintype.equivOfCardEq ((count_fib xs a).trans (((List.perm_iff_count.mp h) a).trans (count_fib ys a).symm))
  exact ⟨Equiv.ofFiberEquiv f,Equiv.ofFiberEquiv_map f⟩

def resize {m n : ℕ} (h : m=n) : Fin m ≃ Fin n where
  toFun i := ⟨i.val,h ▸ i.isLt⟩
  invFun i := ⟨i.val,h.symm ▸ i.isLt⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem reindexFn {α : Type*} {n k : ℕ} {f : Fin n→α} {g : Fin k→α}
    (h : (List.ofFn f).Perm (List.ofFn g)) :
    ∃ e : Fin n ≃ Fin k, ∀ i, g (e i)=f i := by
  obtain ⟨e,he⟩ := reindex h
  let a := resize (List.length_ofFn (f:=f))
  let b := resize (List.length_ofFn (f:=g))
  refine ⟨a.symm.trans (e.trans b),fun i => ?_⟩
  simpa [a,b,resize,List.get_eq_getElem] using he (a.symm i)

theorem of_sorted_eq {α : Type*} {xs ys : List α} (cmp : α→α→Bool)
    (h : xs.mergeSort cmp=ys.mergeSort cmp) : xs.Perm ys :=
  (List.mergeSort_perm xs cmp).symm.trans (h ▸ List.mergeSort_perm ys cmp)

#print axioms reindex
end Sun34.ListQuota