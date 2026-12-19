import QuotaMoves
import PairAllocation
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

namespace Sun34.Dominance
open Finset Pairs
open scoped Classical
noncomputable section
variable {I Q:Type*} [Fintype I] [Fintype Q] {k:ℕ}

def ferrers (q:I→Q) (lim:∀v,cap q v≤k) (x:I):Fin k :=
  let i:Fin (cap q (q x)) := (enum q (q x)).symm ⟨x,rfl⟩
  ⟨i.val,lt_of_lt_of_le i.isLt (lim _)⟩

theorem ferrers_at (q:I→Q) (lim:∀v,cap q v≤k) (z:Q) (v:Fin (cap q z)) :
    (ferrers q lim (enum q z v)).val=v.val := by
  change ((enum q (q (enum q z v))).symm ⟨(enum q z v).val,rfl⟩).val=v.val
  generalize hy : enum q z v=y
  obtain ⟨x,hx⟩ := y
  dsimp only
  subst z
  have eq : ((enum q (q x)).symm ⟨x,rfl⟩)=v := (Equiv.symm_apply_eq _).mpr hy.symm
  exact congrArg Fin.val eq

theorem ferrers_simple (q:I→Q) (lim:∀v,cap q v≤k) : Simple (ferrers q lim) q := by
  intro i j eq
  have c:q i=q j:=congrArg Prod.snd eq
  let vi :Fin (cap q (q i)):=(enum q _).symm ⟨i,rfl⟩
  let vj :Fin (cap q (q i)):=(enum q _).symm ⟨j,c.symm⟩
  have hi : (enum q _ vi).val=i := congrArg Subtype.val ((enum q _).apply_symm_apply _)
  have hj : (enum q _ vj).val=j := congrArg Subtype.val ((enum q _).apply_symm_apply _)
  have er : (ferrers q lim i).val=(ferrers q lim j).val := congrArg (fun u:Fin k×Q=>u.1.val) eq
  rw [←hi,←hj,ferrers_at,ferrers_at] at er
  exact hi.symm.trans ((congrArg (fun v:Fin (cap q (q i))=>(enum q _ v).val) (Fin.ext er)).trans hj)

theorem ferrers_row (q:I→Q) (lim:∀v,cap q v≤k) (j:Fin k) :
    sums (ferrers q lim) j=∑ z:Q,if j.val<cap q z then 1 else 0 := by
  classical
  let s := ferrers q lim
  let f (x:↥(row s j)) : {z:Q // j.val<cap q z} :=
    ⟨q x.val, by
      have eq:s x.val=j := (mem_filter.mp x.property).2
      exact lt_of_eq_of_lt (congrArg Fin.val eq).symm ((enum q (q x.val)).symm ⟨x.val,rfl⟩).isLt⟩
  have bij : Function.Bijective f := by
    constructor
    · intro x y eq
      apply Subtype.ext
      exact ferrers_simple q lim (Prod.ext ((mem_filter.mp x.property).2.trans (mem_filter.mp y.property).2.symm) (congrArg Subtype.val eq))
    · rintro ⟨z,h⟩
      let v : Fin (cap q z):=⟨j.val,h⟩
      let y:=enum q z v
      have ey:s y=j := Fin.ext (ferrers_at q lim z v)
      exact ⟨⟨y.val,mem_filter.mpr ⟨mem_univ _,ey⟩⟩,Subtype.ext y.property⟩
  calc sums s j = Fintype.card ↥(row s j) := (Fintype.card_coe _).symm
  _ = Fintype.card {z:Q // j.val<cap q z} := Fintype.card_congr (Equiv.ofBijective f bij)
  _ = _ := by rw [Fintype.card_subtype,Finset.card_filter]

private theorem clipped (t v:ℕ) (hv:v≤k):
    (∑i∈init (k:=k) t, if i.val<v then 1 else 0)=min t v := by
  classical
  let D:Finset (Fin k):=(init t).filter (fun i=>i.val<v)
  have eq : (∑i∈init (k:=k) t, if i.val<v then 1 else 0)=D.card := (Finset.card_filter _ _).symm
  rw [eq,←Fintype.card_fin (min t v),←Fintype.card_coe D]
  apply Fintype.card_congr
  exact {toFun := fun x=>⟨x.val.val, lt_min ((mem_filter.mp (mem_filter.mp x.property).1).2) (mem_filter.mp x.property).2⟩,
         invFun := fun x=>⟨⟨x.val,lt_of_lt_of_le (lt_of_lt_of_le x.isLt (min_le_right ..)) hv⟩,
           mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,lt_of_lt_of_le x.isLt (min_le_left ..)⟩,
             lt_of_lt_of_le x.isLt (min_le_right ..)⟩⟩,
         left_inv := by intro x; rfl,right_inv := by intro x; rfl}

theorem ferrers_prefix (q:I→Q) (lim:∀v,cap q v≤k) (t:ℕ):
    pref (sums (ferrers q lim)) t=∑z,min t (cap q z) := by
  classical
  simp only [pref,ferrers_row]
  rw [Finset.sum_comm]
  exact sum_congr rfl (fun z _=>clipped _ _ (lim z))

theorem galeRyser (q:I→Q) (a:Fin k→ℕ) (mon:Antitone a) (lim:∀v,cap q v≤k)
    (h:∀t,pref a t≤∑v,min t (cap q v)) (total:∑i,a i=Fintype.card I):
    ∃ t:I→Fin k, Simple t q ∧ sums t=a := by
  let s:=ferrers q lim
  apply realizes q s a mon (ferrers_simple q lim)
  · intro t; rw [ferrers_prefix]; exact h t
  · exact total.trans (sum_sums s).symm

#print axioms galeRyser
end
end Sun34.Dominance