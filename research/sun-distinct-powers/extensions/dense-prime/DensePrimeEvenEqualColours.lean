import DensePrimeEvenEqualRotation

/-! Reindex the bottom colours of the equal-gap construction. Each odd
colour has the two residues of the ordinary successor table; each even
colour has its two original midpoint positions, with just positions
zero and a+m removed. The exceptional source at row a-1 in the second
layer fills midpoint position a. -/
namespace DensePrime.EvenEqualColours

open DensePrime.EvenEqualRotation

def Live (m a : Nat) (e : Bool × Nat) : Prop :=
  e.2<2*m ∧ if e.1 then e.2≠a else e.2≠0

def colour (m a : Nat) (e : Bool × Nat) : Nat :=
  (e.2 + if e.1 then pc m a e.2 else sigma m a e.2)%(2*m)

def mid (m a x : Nat) : Nat :=
  if x<a ∨ a+m<x then x
  else if (x-a)%2=0 then x+1 else x-1

def invMid (m a x : Nat) : Nat :=
  if x<a ∨ a+m<x then x
  else if (x-a)%2=0 then x+1 else x-1

def oddSource (m a x : Nat) : Bool × Nat :=
  if x+1=a then (false,a+m) else if x=a then (false,a+1) else (true,x)

def evenSource (m a x : Nat) : Bool × Nat :=
  if x=a then (true,a-1) else (false,invMid m a x)

private theorem shift {m x : Nat} : (x+2*m)%(2*m)=x%(2*m) := by
  rw [Nat.add_mod x (2*m) (2*m),Nat.mod_self,Nat.add_zero,Nat.mod_mod]

private theorem strip {n x : Nat} (hx : x<2*n) :
    x%n=if x<n then x else x-n := by
  split
  · exact Nat.mod_eq_of_lt (by assumption)
  · have e : x=(x-n)+n := by omega
    conv => lhs; rw [e]
    rw [Nat.add_mod,Nat.mod_self,Nat.add_zero,Nat.mod_mod,Nat.mod_eq_of_lt (by omega)]

private theorem sigma_mid {m a x : Nat} (hm : m%2=0)
    (h₁ : x≠a+1) (h₂ : x≠a+m) :
    x+sigma m a x=2*mid m a x := by
  unfold sigma mid
  split_ifs <;> omega

private theorem mid_properties {m a x : Nat} (hm : 4≤m) (he : m%2=0)
    (ha : 0<a) (ha' : a<m) (hx : x<2*m) (h₀ : x≠0)
    (h₁ : x≠a+1) (h₂ : x≠a+m) :
    mid m a x<2*m ∧ mid m a x≠0 ∧ mid m a x≠a ∧ mid m a x≠a+m ∧
      invMid m a (mid m a x)=x := by
  unfold mid invMid
  split_ifs <;> omega

private theorem invMid_properties {m a x : Nat} (hm : 4≤m) (he : m%2=0)
    (ha : 0<a) (ha' : a<m) (hx : x<2*m) (h₀ : x≠0)
    (h₁ : x≠a) (h₂ : x≠a+m) :
    invMid m a x<2*m ∧ invMid m a x≠0 ∧
    invMid m a x≠a+1 ∧ invMid m a x≠a+m ∧ mid m a (invMid m a x)=x := by
  unfold mid invMid
  split_ifs <;> omega

private theorem first_boundary {m a : Nat} (hm : 4≤m) (ha : 0<a) (ha' : a<m) :
    colour m a (false,a+m)=(2*(a-1)+1)%(2*m) ∧
    colour m a (false,a+1)=(2*a+1)%(2*m) := by
  have s₁ : sigma m a (a+m)=a+m-1 := by
    unfold sigma
    split_ifs <;> omega
  have s₂ : sigma m a (a+1)=a := by
    unfold sigma
    split_ifs <;> omega
  constructor
  · change ((a+m)+sigma m a (a+m))%(2*m)=_
    rw [s₁,show a+m+(a+m-1)=(2*(a-1)+1)+2*m by omega,shift]
  · change ((a+1)+sigma m a (a+1))%(2*m)=_
    rw [s₂,show a+1+a=2*a+1 by omega]

private theorem second_regular {m a x : Nat} (ha : a<m) (hx : x<2*m)
    (he : x+1≠a) : colour m a (true,x)=(2*x+1)%(2*m) := by
  change (x+pc m a x)%(2*m)=_
  unfold pc
  by_cases e : x+1=2*m
  · rw [if_pos e,Nat.add_zero,
      show 2*x+1=x+2*m by omega,shift]
  · rw [if_neg e,if_neg he,show x+(x+1)=2*x+1 by omega]

private theorem second_special {m a : Nat} (hm : 4≤m) (ha : 0<a) (ha' : a<m) :
    colour m a (true,a-1)=(2*a)%(2*m) := by
  change ((a-1)+pc m a (a-1))%(2*m)=_
  have hpc : pc m a (a-1)=a+1 := by
    unfold pc
    split_ifs <;> omega
  rw [hpc,show a-1+(a+1)=2*a by omega]

/-- The odd table, with its two exceptional positions supplied by the
first-layer rotation. -/
theorem oddSource_label {m a x : Nat} (hm : 4≤m) (ha : 0<a)
    (ha' : a<m) (hx : x<2*m) :
    Live m a (oddSource m a x) ∧ colour m a (oddSource m a x)=(2*x+1)%(2*m) := by
  unfold oddSource
  by_cases h : x+1=a
  · rw [if_pos h,show x=a-1 by omega]
    exact ⟨by unfold Live; dsimp; omega,(first_boundary hm ha ha').1⟩
  · rw [if_neg h]
    by_cases h' : x=a
    · subst x
      rw [if_pos rfl]
      exact ⟨by unfold Live; dsimp; omega,(first_boundary hm ha ha').2⟩
    · rw [if_neg h']
      exact ⟨by unfold Live; exact ⟨hx,h'⟩,second_regular ha' hx h⟩

theorem oddSource_injective {m a : Nat} (hm : 4≤m) (ha : 0<a) :
    Function.Injective (oddSource m a) := by
  intro x y e
  unfold oddSource at e
  split_ifs at e <;> simp at e <;> omega

/-- All even midpoint positions except zero and a+m occur. -/
theorem evenSource_label {m a x : Nat} (hm : 4≤m) (he : m%2=0)
    (ha : 0<a) (ha' : a<m) (hx : x<2*m) (h₀ : x≠0) (h₁ : x≠a+m) :
    Live m a (evenSource m a x) ∧ colour m a (evenSource m a x)=(2*x)%(2*m) := by
  unfold evenSource
  by_cases h : x=a
  · subst x
    rw [if_pos rfl]
    exact ⟨by unfold Live; dsimp; omega,second_special hm ha ha'⟩
  · rw [if_neg h]
    obtain ⟨i₀,i₁,i₂,i₃,i₄⟩ := invMid_properties hm he ha ha' hx h₀ h h₁
    refine ⟨by unfold Live; exact ⟨i₀,i₁⟩,?_⟩
    change (invMid m a x+sigma m a (invMid m a x))%(2*m)=_
    rw [sigma_mid he i₂ i₃,i₄]

theorem evenSource_injective {m a x y : Nat} (hm : 4≤m) (he : m%2=0)
    (ha : 0<a) (ha' : a<m) (hx : x<2*m) (hy : y<2*m)
    (hx₀ : x≠0) (hy₀ : y≠0) (hx₁ : x≠a+m) (hy₁ : y≠a+m)
    (e : evenSource m a x=evenSource m a y) : x=y := by
  unfold evenSource at e
  by_cases p : x=a <;> by_cases q : y=a
  · exact p.trans q.symm
  · simp [p,q] at e
  · simp [p,q] at e
  · simp only [if_neg p,if_neg q,Prod.mk.injEq,true_and] at e
    have f := congrArg (mid m a) e
    rw [(invMid_properties hm he ha ha' hx hx₀ p hx₁).2.2.2.2,
      (invMid_properties hm he ha ha' hy hy₀ q hy₁).2.2.2.2] at f
    exact f

/-- Every live triple comes from one of the two indexed colour lists. -/
theorem source_complete {m a : Nat} (hm : 4≤m) (he : m%2=0)
    (ha : 0<a) (ha' : a<m) (e : Bool × Nat) (E : Live m a e) :
    (∃ x, x<2*m ∧ oddSource m a x=e) ∨
    (∃ x, x<2*m ∧ x≠0 ∧ x≠a+m ∧ evenSource m a x=e) := by
  rcases e with ⟨b,x⟩
  cases b
  · have hx : x<2*m := E.1
    have h₀ : x≠0 := E.2
    by_cases h₁ : x=a+1
    · have aa : a+1≠a := by omega
      exact Or.inl ⟨a,by omega,by simp [oddSource,aa,h₁]⟩
    by_cases h₂ : x=a+m
    · have aa : a-1+1=a := by omega
      exact Or.inl ⟨a-1,by omega,by simp [oddSource,aa,h₂]⟩
    obtain ⟨p,q,r,s,t⟩ := mid_properties hm he ha ha' hx h₀ h₁ h₂
    exact Or.inr ⟨mid m a x,p,q,s,by simp [evenSource,r,t]⟩
  · have hx : x<2*m := E.1
    have h₀ : x≠a := E.2
    by_cases h₁ : x+1=a
    · exact Or.inr ⟨a,by omega,by omega,by omega,by
        simp [evenSource,show a-1=x by omega]⟩
    · exact Or.inl ⟨x,hx,by simp [oddSource,h₁,h₀]⟩

private theorem tag_even {m x : Nat} (hx : x<2*m) :
    (2*x)%(2*m)=2*(if x<m then x else x-m) := by
  rw [strip (by omega : 2*x<2*(2*m))]
  split_ifs <;> omega

private theorem tag_odd {m x : Nat} (hx : x<2*m) :
    (2*x+1)%(2*m)=2*(if x<m then x else x-m)+1 := by
  rw [strip (by omega : 2*x+1<2*(2*m))]
  split_ifs <;> omega

private theorem ordinal_fibre {m x k : Nat} (hx : x<2*m) (hk : k<m) :
    (if x<m then x else x-m)=k ↔ x=k ∨ x=k+m := by
  split <;> omega

/-- Exact two named occurrences of each odd colour. -/
theorem odd_fibre {m a k : Nat} (hm : 4≤m) (he : m%2=0)
    (ha : 0<a) (ha' : a<m) (hk : k<m) {e : Bool × Nat} (E : Live m a e) :
    colour m a e=2*k+1 ↔ e=oddSource m a k ∨ e=oddSource m a (k+m) := by
  constructor
  · intro H
    rcases source_complete hm he ha ha' e E with ⟨x,hx,rfl⟩ | ⟨x,hx,hz,hmx,rfl⟩
    · rw [(oddSource_label hm ha ha' hx).2,tag_odd hx] at H
      have h : (if x<m then x else x-m)=k := by omega
      rcases (ordinal_fibre hx hk).mp h with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rw [(evenSource_label hm he ha ha' hx hz hmx).2,tag_even hx] at H
      omega
  · rintro (rfl | rfl)
    · rw [(oddSource_label hm ha ha' (by omega : k<2*m)).2,tag_odd (by omega : k<2*m),if_pos hk]
    · have hb : k+m<2*m := by omega
      rw [(oddSource_label hm ha ha' hb).2,tag_odd hb,if_neg (by omega : ¬ k+m<m)]
      omega

/-- The fibre of an even colour is exactly the permitted midpoint
positions: both unless k=0 or k=a, in which case one is deleted. -/
theorem even_fibre {m a k : Nat} (hm : 4≤m) (he : m%2=0)
    (ha : 0<a) (ha' : a<m) (hk : k<m) {e : Bool × Nat} (E : Live m a e) :
    colour m a e=2*k ↔
    (k≠0 ∧ e=evenSource m a k) ∨ (k≠a ∧ e=evenSource m a (k+m)) := by
  constructor
  · intro H
    rcases source_complete hm he ha ha' e E with ⟨x,hx,rfl⟩ | ⟨x,hx,hz,hmx,rfl⟩
    · rw [(oddSource_label hm ha ha' hx).2,tag_odd hx] at H
      omega
    · rw [(evenSource_label hm he ha ha' hx hz hmx).2,tag_even hx] at H
      have h : (if x<m then x else x-m)=k := by omega
      rcases (ordinal_fibre hx hk).mp h with rfl | rfl
      · exact Or.inl ⟨hz,rfl⟩
      · exact Or.inr ⟨by omega,rfl⟩
  · rintro (⟨q,rfl⟩ | ⟨q,rfl⟩)
    · have hb : k<2*m := by omega
      rw [(evenSource_label hm he ha ha' hb q (by omega)).2,tag_even hb,if_pos hk]
    · have hb : k+m<2*m := by omega
      rw [(evenSource_label hm he ha ha' hb (by omega) (by omega)).2,tag_even hb,
        if_neg (by omega : ¬ k+m<m)]
      omega

#print axioms oddSource_label
#print axioms oddSource_injective
#print axioms evenSource_label
#print axioms evenSource_injective
#print axioms source_complete
#print axioms odd_fibre
#print axioms even_fibre

end DensePrime.EvenEqualColours
