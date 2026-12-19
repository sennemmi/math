import AffineFits

/-! The sum-zero four-label lemma in the F₂-plane. Either opposite
labels form two equal pairs, or all four labels differ; in that case the
120-degree linear rotation is a complete mapping. This proof branches
only on coincidences among the four actual labels, not on a table of inputs. -/
namespace Sun34.Elementary
open Function Finset
abbrev Plane := ZMod 2 × ZMod 2
private theorem expP : ∀ z:Plane,z+z=0 := by decide +kernel
private def turn (v:Plane) : Plane := (v.2,v.1+v.2)
private theorem turn_inj : ∀ x y:Plane,turn x=turn y→x=y := by decide +kernel
private theorem turned_inj : ∀ x y:Plane,turn x+x=turn y+y→x=y := by decide +kernel

theorem sum_zero_eq {H:Type*} [AddCommGroup H] (e:∀u:H,u+u=0) (x y:H) :
    x+y=0 ↔ x=y := by
  constructor
  · intro eq; exact add_right_cancel (eq.trans (e y).symm)
  · rintro rfl; exact e _

private theorem pairOpp (a b c d:Plane) (h:a+b+c+d=0) : a=b ↔ c=d := by
  have hd:= (sum_zero_eq expP (a+b) (c+d)).mp (by simpa only [add_assoc] using h)
  rw [←sum_zero_eq expP a b,←sum_zero_eq expP c d,hd]

private theorem twoPairs (t:Fin 4→Plane) (P:Finset (Fin 4)) (count:P.card=2)
    (u v:Plane) (desc:∀ i,t i=if i∈P then v else u) : Fits Set.univ t := by
  classical
  let x : Fin 4 ≃ Plane := Fintype.equivOfCardEq (by decide)
  apply Fits.monotone (S:=Set.range x) _ (Set.subset_univ _)
  apply Fits.fromMatch x t x.injective
  by_cases eq:u=v
  · exact constant x t x.injective v (by intro i; rw [desc,eq]; simp)
  apply two_shift x t x.injective u v expP
  · intro i; rw [desc]; split <;> simp
  · left
    have same : (univ.filter fun i=>t i=v)=P := by
      ext i; by_cases mem:i∈P <;> simp [desc,mem,eq]
    rw [same,count]

theorem quartet (t:Fin 4→Plane) (zero:t 0+t 1+t 2+t 3=0) : Fits Set.univ t := by
  have ab:=pairOpp _ _ _ _ zero
  have ac:=pairOpp (t 0) (t 2) (t 1) (t 3) (by simpa only [add_assoc,add_comm,add_left_comm] using zero)
  have bc:=pairOpp (t 1) (t 2) (t 0) (t 3) (by simpa only [add_assoc,add_comm,add_left_comm] using zero)
  by_cases h:t 0=t 1
  · apply twoPairs t {2,3} (by decide) (t 0) (t 2)
    intro i; fin_cases i <;> simp [h,ab.mp h]
  by_cases k:t 0=t 2
  · apply twoPairs t {1,3} (by decide) (t 0) (t 1)
    intro i; fin_cases i <;> simp [k,ac.mp k]
  by_cases l:t 1=t 2
  · apply twoPairs t {1,2} (by decide) (t 0) (t 1)
    intro i; fin_cases i <;> simp [l,bc.mp l]
  have inj:Injective t := by
    have h23:t 2≠t 3:=mt ab.mpr h
    have h13:t 1≠t 3:=mt ac.mpr k
    have h03:t 0≠t 3:=mt bc.mpr l
    intro i j eq
    fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; first | exact h eq | exact k eq | exact l eq | exact h23 eq | exact h13 eq | exact h03 eq | exact (Ne.symm h) eq | exact (Ne.symm k) eq | exact (Ne.symm l) eq | exact (Ne.symm h23) eq | exact (Ne.symm h13) eq | exact (Ne.symm h03) eq)
  refine ⟨turn∘t,(fun _ _ e=>inj (turn_inj _ _ e)),fun _=>trivial,?_⟩
  exact fun _ _ e=>inj (turned_inj _ _ e)

#print axioms quartet
end Sun34.Elementary