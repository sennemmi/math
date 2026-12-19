import DominanceMove
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Card
import Lean.Elab.Tactic.Omega

namespace Sun34.Dominance
open Finset
variable {I Q : Type*} [Fintype I] [DecidableEq Q] {k:ℕ}
def row (s:I→Fin k) (j:Fin k):Finset I := univ.filter (fun i=>s i=j)
def sums (s:I→Fin k) (j:Fin k):ℕ := (row s j).card
def Simple (s:I→Fin k) (q:I→Q):Prop := Function.Injective fun i=>(s i,q i)

theorem donate (s:I→Fin k) (q:I→Q) (h:Simple s q) (i j:Fin k)
    (ij:i≠j) (big:sums s j<sums s i):
    ∃ t:I→Fin k,Simple t q ∧ sums t=move (sums s) i j := by
  classical
  have injrow (v:Fin k) : Set.InjOn q (row s v) := by
    intro x hx y hy e
    exact h (Prod.ext ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) e)
  have notsub : ¬(row s i).image q⊆(row s j).image q := by
    intro sub
    have ee:=card_le_card sub
    rw [card_image_of_injOn (injrow i),card_image_of_injOn (injrow j)] at ee
    exact (not_le_of_gt big) ee
  obtain ⟨c,hi,hj⟩ := not_subset.mp notsub
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
  have xi:s x=i := (mem_filter.mp hx).2
  let t (y:I):Fin k := if y=x then j else s y
  have sj : x∉row s j := fun hj'=>ij (xi.symm.trans (mem_filter.mp hj').2)
  have safe (y:I) (sy:s y=j):q x≠q y := fun e=>hj (mem_image.mpr ⟨y,mem_filter.mpr ⟨mem_univ _,sy⟩,e.symm⟩)
  refine ⟨t,?_,?_⟩
  · intro a b eq
    have et : t a=t b := congrArg Prod.fst eq
    have ec : q a=q b := congrArg Prod.snd eq
    by_cases ea:a=x <;> by_cases eb:b=x
    · exact ea.trans eb.symm
    · subst a; simp only [t,if_pos rfl,if_neg eb] at et
      exact (safe b et.symm ec).elim
    · subst b; simp only [t,if_pos rfl,if_neg ea] at et
      exact (safe a et ec.symm).elim
    · exact h (Prod.ext (by simpa only [t,if_neg ea,if_neg eb] using et) ec)
  · funext v; by_cases e:v=i
    · subst v
      have he : row t i=(row s i).erase x := by
        ext y; by_cases ey:y=x <;> simp [row,t,ey,ij.symm]
      simp [sums,he,move,card_erase_of_mem hx]
    · by_cases ej:v=j
      · subst v
        have he : row t j=insert x (row s j) := by
          ext y; by_cases ey:y=x <;> simp [row,t,ey]
        simp [sums,he,move,e,sj]
      · have he : row t v=row s v := by
          ext y; by_cases ey:y=x <;> simp [row,t,ey,xi,Ne.symm e,Ne.symm ej]
        simp [sums,he,move,e,ej]

theorem sum_sums (f:I→Fin k) : ∑i,sums f i=Fintype.card I := by
  have ff := Fintype.card_congr (Equiv.sigmaFiberEquiv f)
  simp only [Fintype.card_sigma] at ff
  refine Eq.trans (Finset.sum_congr rfl fun v _=>?_) ff
  change (row f v).card=_
  exact (Fintype.card_coe _).symm.trans (Fintype.card_congr (Equiv.subtypeEquivRight (fun y=>by simp [row])))

theorem realizes (q:I→Q) (s:I→Fin k) (a:Fin k→ℕ) (mon:Antitone a)
    (h:Simple s q) (dom:Dom (sums s) a) (total:∑ i,a i=∑ i,sums s i) :
    ∃ t:I→Fin k,Simple t q ∧ sums t=a := by
  classical
  generalize size : chips a (sums s)=z
  induction z using Nat.strong_induction_on generalizing s with
  | h z ih =>
    by_cases neg : ∃j,sums s j<a j
    · obtain ⟨i,j,ij,pr,dj,ear⟩:=source a _ dom neg
      have big : sums s j<sums s i := lt_trans (lt_of_lt_of_le dj (mon ij.le)) pr
      obtain ⟨t,ht,update⟩:=donate s q h i j ij.ne big
      have de := decreases a (sums s) i j ij.ne pr dj
      have next : chips a (sums t)<z := by rw [update,←size]; exact de
      apply ih _ next t ht (by rw [update]; exact keep a _ i j ij pr dj ear dom) _ rfl
      exact total.trans ((sum_sums s).trans (sum_sums t).symm)
    · push_neg at neg
      refine ⟨s,h,funext fun j=>le_antisymm ?_ (neg j)⟩
      by_contra! strict
      have less := Finset.sum_lt_sum (fun i _=>neg i) ⟨j,mem_univ _,strict⟩
      omega

#print axioms donate
#print axioms realizes
end Sun34.Dominance