import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.SplitIfs
import Lean.Elab.Tactic.Omega

/-! The second-layer path in the difficult mod-4 rotation branch,
written as a partial permutation with explicit inverse. The closing
arrow `0 → 2*a` is artificial and is omitted from the board. -/
namespace DensePrime.EvenModFourPath

def next (a n x : Nat) : Nat :=
  let j := x/2
  if x=0 then 2*a else
  if x%2=0 then
    if a≤j then 2*(j-a+1)+1 else 2*(n+j)+1
  else
    if j=0 then 2*(a-1) else if j<n then 2*(a+j) else
      if j=n then 1 else 2*(j-n-1)

def prev (a n y : Nat) : Nat :=
  let j := y/2
  if y=2*a then 0 else
  if y%2=0 then
    if a<j then 2*(j-a)+1 else if j+1=a then 1 else 2*(n+j+1)+1
  else
    if j=0 then 2*n+1 else if j≤n then 2*(a+j-1) else 2*(j-n)

theorem next_lt {a n x : Nat} (ha : 0<a) (hn : 0<n) (hx : x<2*(a+n)) :
    next a n x<2*(a+n) := by
  unfold next
  dsimp only
  split_ifs <;> omega

theorem prev_lt {a n y : Nat} (ha : 0<a) (hn : 0<n) (hy : y<2*(a+n)) :
    prev a n y<2*(a+n) := by
  unfold prev
  dsimp only
  split_ifs <;> omega

private theorem half_even (v : ℕ) : 2*v/2=v := by omega
private theorem half_odd (v : ℕ) : (2*v+1)/2=v := by omega
private theorem mod_even (v : ℕ) : 2*v%2=0 := by omega
private theorem mod_odd (v : ℕ) : (2*v+1)%2=1 := by omega

theorem prev_next {a n x : Nat} (ha : 0<a) (hn : 0<n) (hx : x<2*(a+n)) :
    prev a n (next a n x)=x := by
  let j := x/2
  have e : x=2*j ∨ x=2*j+1 := by dsimp [j]; omega
  rcases e with e|e <;> rw [e] at hx ⊢ <;> unfold next <;>
    simp only [half_even, half_odd, mod_even, mod_odd] <;>
    split_ifs <;> unfold prev <;>
    simp only [half_even, half_odd, mod_even, mod_odd] <;>
    split_ifs <;> first | contradiction | omega

theorem next_prev {a n x : Nat} (ha : 0<a) (hn : 0<n) (hx : x<2*(a+n)) :
    next a n (prev a n x)=x := by
  let j := x/2
  have e : x=2*j ∨ x=2*j+1 := by dsimp [j]; omega
  rcases e with e|e <;> rw [e] at hx ⊢ <;> unfold prev <;>
    simp only [half_even, half_odd, mod_even, mod_odd] <;>
    split_ifs <;> unfold next <;>
    simp only [half_even, half_odd, mod_even, mod_odd] <;>
    split_ifs <;> first | contradiction | omega

theorem next_zero (a n : Nat) : next a n 0=2*a := by simp [next]
theorem prev_missing (a n : Nat) : prev a n (2*a)=0 := by simp [prev]

theorem injective {a n x y : Nat} (ha : 0<a) (hn : 0<n)
    (hx : x<2*(a+n)) (hy : y<2*(a+n)) (he : next a n x=next a n y) : x=y := by
  have h := congrArg (prev a n) he
  rwa [prev_next ha hn hx,prev_next ha hn hy] at h

/-- The actual second projected layer, omitting the closing arrow. -/
theorem covers {a n y : Nat} (ha : 0<a) (hn : 0<n) (hy : y<2*(a+n)) :
    y≠2*a ↔ ∃ x, x<2*(a+n) ∧ x≠0 ∧ next a n x=y := by
  constructor
  · intro hh
    refine ⟨prev a n y,prev_lt ha hn hy,?_,next_prev ha hn hy⟩
    intro e
    apply hh
    rw [←next_prev ha hn hy,e,next_zero]
  · rintro ⟨x,hx,hz,he⟩ hY
    apply hz
    apply injective ha hn hx (by omega : 0<2*(a+n))
    rw [he,hY,next_zero]

/-- Along the non-artificial arrows the only same-parity edge leaves
`O_n`, entering `O_0`. -/
theorem parity_iff {a n x : Nat} (ha : 0<a) (hn : 0<n) (hx : x<2*(a+n)) (hx₀ : x≠0) :
    (x+next a n x)%2=0 ↔ x=2*n+1 := by
  unfold next
  rw [if_neg hx₀]
  split_ifs <;> omega

theorem seam {a n : Nat} (ha : 0<a) (hn : 0<n) : next a n (2*n+1)=1 := by
  unfold next
  have h₁ : 2*n+1≠0 := by omega
  have h₂ : (2*n+1)%2≠0 := by omega
  have h₃ : (2*n+1)/2=n := by omega
  simp [h₁,h₂,h₃,hn,ne_of_gt hn]

/-- The odd colour is encoded by the same label as the paper edge table. -/
theorem out_even {a n j : Nat} (ha : 0<a) (hn : 0<n) (hj : j<a+n) (hj₀ : 0<j) :
    ((2*j+next a n (2*j))/2)%(a+n)=(if a≤j then 2*j-a+1 else 2*j+n)%(a+n) := by
  unfold next
  have hz : 2*j≠0 := by omega
  have he : (2*j)%2=0 := by omega
  have hj' : (2*j)/2=j := by omega
  simp only [if_neg hz,if_pos he,hj']
  split_ifs <;> congr 1 <;> omega

theorem in_even {a n j : Nat} (ha : 0<a) (hn : 0<n) (hj : j<a+n) (hja : j≠a) :
    ((2*j+prev a n (2*j))/2)%(a+n)=(if a<j then 2*j-a else 2*j+n+1)%(a+n) := by
  unfold prev
  have hz : 2*j≠2*a := by omega
  have he : (2*j)%2=0 := by omega
  have hj' : (2*j)/2=j := by omega
  simp only [if_neg hz,if_pos he,hj']
  split_ifs with hi hi' <;> try (congr 1 <;> omega)
  have h : 2*j+n+1=j+(a+n) := by omega
  rw [show (2*j+1)/2=j by omega,h,Nat.add_mod,Nat.mod_self,Nat.add_zero,Nat.mod_mod]

theorem in_odd {a n j : Nat} (ha : 0<a) (hn : 0<n) (hj : j<a+n) (hj₀ : 0<j) :
    ((2*j+1+prev a n (2*j+1))/2)%(a+n)=
      (if j≤n then 2*j+a-1 else 2*j-n)%(a+n) := by
  unfold prev
  have hz : 2*j+1≠2*a := by omega
  have he : (2*j+1)%2≠0 := by omega
  have hj' : (2*j+1)/2=j := by omega
  simp only [if_neg hz,if_neg he,hj',if_neg (Nat.ne_of_gt hj₀)]
  split_ifs <;> congr 1 <;> omega

theorem out_odd {a n j : Nat} (ha : 0<a) (hn : 0<n) (hj : j<a+n) (hjn : j≠n) :
    ((2*j+1+next a n (2*j+1))/2)%(a+n) =
      (if j=0 then a-1 else if j<n then 2*j+a else 2*j-n-1)%(a+n) := by
  unfold next
  have hz : 2*j+1≠0 := by omega
  have he : (2*j+1)%2≠0 := by omega
  have hj' : (2*j+1)/2=j := by omega
  simp only [if_neg hz,if_neg he,hj']
  split_ifs <;> (try contradiction) <;> congr 1 <;> omega

#print axioms covers
#print axioms parity_iff
#print axioms out_even
#print axioms in_even
#print axioms in_odd
#print axioms out_odd

end DensePrime.EvenModFourPath
