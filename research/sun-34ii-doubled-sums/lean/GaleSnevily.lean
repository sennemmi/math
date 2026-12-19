import Ferrers
import QuotaSnevily

/-! Explicit one-direction criterion. Rows can be numbered arbitrarily, provided
they are in decreasing order. Columns may be compressed to the finite observed
labels, even when Q itself is infinite. The only external theorem is supplied
as a mathematical hypothesis, never an added Lean axiom. -/
namespace Sun34.Quota
open Finset Pairs Dominance
open scoped Classical
noncomputable section
variable {I E Q J:Type*} [Fintype I] [Fintype E] [Fintype J]
  [AddCommGroup E] [AddCommGroup Q] {k:ℕ}

theorem cap_row (s:I→Fin k) (v:Fin k) : cap s v=sums s v := by
  classical
  let e : Fib s v ≃ ↥(row s v) := Equiv.subtypeEquivRight (fun x=>by simp [row])
  calc cap s v = Fintype.card (Fin (cap s v)) := (Fintype.card_fin _).symm
  _ = Fintype.card ↥(row s v) := Fintype.card_congr ((enum s v).trans e)
  _ = sums s v := Fintype.card_coe _

theorem galeSnevily (hS:OddPart.FiniteOddSnevily)
    (he:∀e:E,e+e=0) (hq:∀z:Q,z+z=0→z=0)
    (a b:I→E×Q) (ha:Function.Injective a) (r:I→Fin k) (q:I→J)
    (sameRow : ∀ i j : I, ((a i).1 = (a j).1) → (r i = r j))
    (sameCol : ∀ i j : I, ((b i).2 = (b j).2) → (q i = q j))
    (mon:Antitone (sums r)) (lim:∀v,cap q v≤k)
    (test:∀t,pref (sums r) t≤∑v,min t (cap q v)) : Matches a b false := by
  classical
  have total : ∑i,sums r i=Fintype.card I := sum_sums r
  obtain ⟨t,hs,eq⟩ := galeRyser q (sums r) mon lim test total
  let f (v:Fin k) : Fib r v ≃ Fib t v := ((enum r v).symm.trans
    (finCongr (show cap r v = cap t v by rw [cap_row,cap_row,eq]))).trans (enum t v)
  let π : Equiv.Perm I := Equiv.ofFiberEquiv f
  have lab (i:I) : t (π i)=r i := (f (r i) ⟨i,rfl⟩).property
  apply fromAssignment hS he hq a b ha π
  intro i j hr hc
  apply π.injective
  apply hs
  exact Prod.ext ((lab i).trans ((sameRow i j hr).trans (lab j).symm)) (sameCol _ _ hc)

private theorem totalRows (s:I→Fin k) : ∑v,sums s v=Fintype.card I := sum_sums s

theorem dominanceDirection (hS:OddPart.FiniteOddSnevily) (he:∀e:E,e+e=0)
    (hq:∀z:Q,z+z=0→z=0) (a b:I→E×Q) (ha:Function.Injective a) (hb:Function.Injective b)
    (ra rb:E≃Fin k) (mon:Antitone (sums (fun i=>ra (a i).1)))
    (dom:Dom (sums (fun i=>rb (b i).1)) (sums (fun i=>ra (a i).1))) : Matches a b false := by
  classical
  let r:=fun i=>ra (a i).1
  let s:=fun i=>rb (b i).1
  let q:=fun i=>(b i).2
  have simple : Simple s q := by
    intro i j eq
    have h₁ : s i = s j := congrArg (fun z : Fin k × Q => z.1) eq
    have h₂ : q i = q j := congrArg (fun z : Fin k × Q => z.2) eq
    exact hb (Prod.ext (rb.injective h₁) h₂)
  obtain ⟨t,hs,eq⟩ := realizes q s (sums r) mon simple dom ((totalRows r).trans (totalRows s).symm)
  let f (v:Fin k) : Fib r v ≃ Fib t v := ((enum r v).symm.trans
    (finCongr (show cap r v = cap t v by rw [cap_row,cap_row,eq]))).trans (enum t v)
  let π : Equiv.Perm I := Equiv.ofFiberEquiv f
  have lab (i:I) : t (π i)=r i := (f (r i) ⟨i,rfl⟩).property
  apply fromAssignment hS he hq a b ha π
  intro i j hr hc
  apply π.injective
  apply hs
  exact Prod.ext ((lab i).trans ((congrArg ra hr).trans (lab j).symm)) hc

theorem comparable (hS:OddPart.FiniteOddSnevily) (he:∀e:E,e+e=0)
    (hq:∀z:Q,z+z=0→z=0) (a b:I→E×Q) (ha:Function.Injective a) (hb:Function.Injective b)
    (ra rb:E≃Fin k) (ma:Antitone (sums (fun i=>ra (a i).1))) (mb:Antitone (sums (fun i=>rb (b i).1)))
    (either:Dom (sums (fun i=>rb (b i).1)) (sums (fun i=>ra (a i).1)) ∨
      Dom (sums (fun i=>ra (a i).1)) (sums (fun i=>rb (b i).1))) : EitherMatch a b := by
  rcases either with ab|ba
  · exact Or.inl (dominanceDirection hS he hq a b ha hb ra rb ma ab)
  · exact Or.inr (Binary.reverse_match _ _ (dominanceDirection hS he hq b a hb ha rb ra mb ba))

#print axioms galeSnevily
#print axioms comparable
end
end Sun34.Quota
