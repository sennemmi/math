import SplitLopsided

namespace Sun34.Differential
open Finset MPBypass.Rainbow
variable {G I : Type*} [AddCommGroup G] [Fintype I] [LinearOrder I]

noncomputable section
open scoped Classical

def dob (x : G) := x+x
def grid (a b : I → G) (p : I×I) := a p.1 + dob (b p.2)

/-- The expanded sum of all nonzero doubled-column differences incident at a
specified row. Original column labels are counted even when two doubles agree. -/
def rowTrip (a b : I → G) (i : I) : Finset (I×I×I) :=
  univ.filter (fun z => z.1≠i ∧ dob (b z.2.1)-dob (b z.2.2)=a z.1-a i)

/-- Nonzero doubled differences incident at a specified column, with their
ordered row-pair multiplicities. -/
def colTrip (a b : I → G) (j : I) : Finset (I×I×I) :=
  univ.filter (fun z => dob (b z.1)≠dob (b j) ∧
    dob (b j)-dob (b z.1)=a z.2.2-a z.2.1)

private lemma diff_eq {x y u v : G} (h : x+u=y+v) : u-v=y-x := by
  apply sub_eq_sub_iff_add_eq_add.mpr
  simpa [add_comm, add_left_comm,add_assoc] using h

private lemma diffrows {c : Cell I → G} (e : Bad c) (l : Line I) :
    (near e l).1 ≠ (far e l).1 := by
  by_cases h : onLine l e.1.1 <;> simp [near,far,h,ne_of_lt e.2.1,ne_of_gt e.2.1]

theorem row_incident (a b : I → G) (i : I) :
    (incident (grid a b) (.inl i)).card ≤ (rowTrip a b i).card := by
  let l : Line I := .inl i
  let tag (e : Bad (grid a b)) := ((far e l).1, (near e l).2, (far e l).2)
  have isrow {e : Bad (grid a b)} (he : e∈incident (grid a b) l) : (near e l).1=i :=
    near_on (mem_filter.mp he).2
  apply card_le_card_of_injOn tag
  · intro e he
    have hr := isrow he
    apply mem_filter.mpr
    refine ⟨mem_univ _, ?_,?_⟩
    · change (far e l).1≠i
      rw [←hr]
      exact (diffrows e l).symm
    · change dob (b (near e l).2)-dob (b (far e l).2)=a (far e l).1-a i
      rw [←hr]; exact diff_eq (near_color e l)
  · intro e he f hf eq
    have e₁ : (far e l).1=(far f l).1 := congrArg (fun v : I×I×I => v.1) eq
    have e₂ : (near e l).2=(near f l).2 := congrArg (fun v : I×I×I => v.2.1) eq
    have e₃ : (far e l).2=(far f l).2 := congrArg (fun v : I×I×I => v.2.2) eq
    have n : near e l=near f l := Prod.ext ((isrow he).trans (isrow hf).symm) e₂
    have f' : far e l=far f l := Prod.ext e₁ e₃
    apply Subtype.ext
    rw [recover e l,recover f l,n,f']

theorem col_incident (a b : I → G) (ha : Function.Injective a) (j : I) :
    (incident (grid a b) (.inr j)).card ≤ (colTrip a b j).card := by
  let l : Line I := .inr j
  let tag (e : Bad (grid a b)) := ((far e l).2, (near e l).1, (far e l).1)
  have iscol {e : Bad (grid a b)} (he : e∈incident (grid a b) l) : (near e l).2=j :=
    near_on (mem_filter.mp he).2
  apply card_le_card_of_injOn tag
  · intro e he
    have hc := iscol he
    have dc : dob (b (near e l).2)-dob (b (far e l).2) = a (far e l).1-a (near e l).1 :=
      diff_eq (near_color e l)
    apply mem_filter.mpr
    refine ⟨mem_univ _, ?_,?_⟩
    · change dob (b (far e l).2)≠dob (b j)
      rw [←hc]
      intro hh
      have eq : a (far e l).1-a (near e l).1=0 := by rw [←dc,hh,sub_self]
      exact (diffrows e l).symm (ha (sub_eq_zero.mp eq))
    · change dob (b j)-dob (b (far e l).2)=a (far e l).1-a (near e l).1
      simpa [hc] using dc
  · intro e he f hf eq
    have e₁ : (far e l).2=(far f l).2 := congrArg (fun v : I×I×I => v.1) eq
    have e₂ : (near e l).1=(near f l).1 := congrArg (fun v : I×I×I => v.2.1) eq
    have e₃ : (far e l).1=(far f l).1 := congrArg (fun v : I×I×I => v.2.2) eq
    have n : near e l=near f l := Prod.ext e₂ ((iscol he).trans (iscol hf).symm)
    have f' : far e l=far f l := Prod.ext e₃ e₁
    apply Subtype.ext
    rw [recover e l,recover f l,n,f']

/-- The finite differential-load criterion, with no bound or injectivity
hypothesis on doubling, on the ambient group size, or on its torsion. -/
theorem forward (a b : I → G) (ha : Function.Injective a) {R C : ℕ}
    (hn : 3≤Fintype.card I) (hr : ∀ i, (rowTrip a b i).card≤R)
    (hc : ∀ j, (colTrip a b j).card≤C) (h : 8*(R+C)≤Fintype.card I*(Fintype.card I-1)) :
    Matches a b false :=
  matching_by_incidence hn (fun i => (row_incident a b i).trans (hr i))
    (fun j => (col_incident a b ha j).trans (hc j)) h

#print axioms forward
end
end Sun34.Differential