import Mathlib.Data.ZMod.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Abel
import Lean.Elab.Tactic.Omega

/-! Direct two-segment parity balancing for the mixed-parity Hamilton path.
A crossing repeated pair and the singleton color pay for the two demands. -/
namespace DensePrime.PathBitBalance

open scoped BigOperators

def atom (a i : Nat) : ZMod 2 := if i = a then 1 else 0
def segment (a b : Nat) (x : Nat → ZMod 2) : ZMod 2 :=
  ∑ i ∈ Finset.Ico a b, x i

private theorem two_zero (a : ZMod 2) : a+a=0 := by
  have h : (2:ZMod 2) = 0 := by decide
  rw [← two_mul, h, zero_mul]

private theorem adjust (x y : ZMod 2) : x+(y+x)=y := by
  calc
    _ = y+(x+x) := by abel
    _ = y := by rw [two_zero,add_zero]

private theorem segment_atom (a b k : Nat) :
    segment a b (atom k) = if a≤k ∧ k<b then 1 else 0 := by
  classical
  simp [segment,atom]

private theorem segment_add (a b : Nat) (x y : Nat → ZMod 2) :
    segment a b (fun i => x i+y i) = segment a b x + segment a b y := by
  simp only [segment, Finset.sum_add_distrib]

private theorem segment_adjusted (a b : Nat) (f k p s : Nat → ZMod 2)
    (u v : ZMod 2) :
    segment a b (fun i => f i + (u*p i + v*s i) + k i) =
      segment a b (fun i => f i + k i) + u*segment a b p + v*segment a b s := by
  unfold segment
  calc
    _ = ∑ i ∈ Finset.Ico a b, (f i+k i + u*p i + v*s i) := by
      apply Finset.sum_congr rfl
      intro i _
      abel
    _ = _ := by simp only [Finset.sum_add_distrib, Finset.mul_sum]

/-- A coloring of the path edges with both prescribed segment parities and
opposite high bits on every repeated-color pair. -/
theorem two_segment_color_bits {m c : Nat} (hm : 2≤m) (hc : 0<c)
    (hce : c<2*m-1) (carry : Nat → ZMod 2) (left right : ZMod 2) :
    ∃ z : Nat → ZMod 2,
      (∀ i, i<m-1 → z i + z (i+m) = 1) ∧
      segment 0 c (fun i => z i + carry i) = left ∧
      segment c (2*m-1) (fun i => z i + carry i) = right := by
  let j := if c≤m then 0 else m-2
  have hj : j<c ∧ c≤j+m ∧ j+m<2*m-1 ∧ j<m-1 := by
    unfold j
    split <;> omega
  let p : Nat → ZMod 2 := fun i => atom j i+atom (j+m) i
  let s : Nat → ZMod 2 := atom (m-1)
  let f : Nat → ZMod 2 := fun i => if m ≤ i then 1 else 0
  let A := segment 0 c (fun i => f i + carry i)
  let B := segment c (2*m-1) (fun i => f i + carry i)
  let da := left+A
  let db := right+B
  let u := if m-1<c then db else da
  let v := da+db
  let z : Nat → ZMod 2 := fun i => f i+(u*p i+v*s i)
  refine ⟨z,?_,?_,?_⟩
  · intro i hi
    have hlow : ¬m ≤ i := by omega
    have hhigh : m ≤ i+m := by omega
    have h1 : i≠m-1 := by omega
    have h2 : i+m≠m-1 := by omega
    have h3 : i≠j+m := by omega
    have h4 : i+m≠j := by omega
    have hp : p i = p (i+m) := by
      by_cases h : i=j
      · have hm0 : m ≠ 0 := by omega
        simp [p,atom,h,hm0]
      · have h' : i+m≠j+m := by omega
        simp [p,atom,h,h',h3,h4]
    simp only [z,f,hlow,hhigh,if_false,if_true,s,atom,h1,h2,mul_zero,add_zero,zero_add,hp]
    calc
      u * p (i+m) + (1+u*p (i+m)) = (1 : ZMod 2) + (u*p (i+m)+u*p (i+m)) := by abel
      _ = 1 := by rw [two_zero,add_zero]
  · have hps : segment 0 c p = 1 := by
      simp [p,segment_add,segment_atom,hj.1,not_lt.mpr hj.2.1]
    have hs : segment 0 c s = if m-1<c then 1 else 0 := by
      simp [s,segment_atom]
    change segment 0 c (fun i => f i+(u*p i+v*s i)+carry i) = left
    rw [segment_adjusted,hps,hs]
    by_cases hc' : m-1<c
    · change A+u*1+v*(if m-1<c then 1 else 0)=left
      simp only [u,if_pos hc',mul_one,v]
      calc
        A+db+(da+db) = A+da+(db+db) := by abel
        _ = left := by rw [two_zero,add_zero]; exact adjust _ _
    · change A+u*1+v*(if m-1<c then 1 else 0)=left
      simp only [u,if_neg hc',mul_one,mul_zero,add_zero]
      exact adjust _ _
  · have hps : segment c (2*m-1) p = 1 := by
      simp [p,segment_add,segment_atom,not_le.mpr hj.1,hj.2.1,hj.2.2.1]
    have hs : segment c (2*m-1) s = if m-1<c then 0 else 1 := by
      have h : m-1<2*m-1 := by omega
      by_cases hs : m-1<c
      · simp [s,segment_atom,h,hs,not_le.mpr hs]
      · simp [s,segment_atom,h,hs,le_of_not_gt hs]
    change segment c (2*m-1) (fun i => f i+(u*p i+v*s i)+carry i) = right
    rw [segment_adjusted,hps,hs]
    by_cases hc' : m-1<c
    · change B+u*1+v*(if m-1<c then 0 else 1)=right
      simp only [u,if_pos hc',mul_one,mul_zero,add_zero]
      exact adjust _ _
    · change B+u*1+v*(if m-1<c then 0 else 1)=right
      simp only [u,if_neg hc',mul_one,v]
      calc
        B+da+(da+db) = B+db+(da+da) := by abel
        _ = right := by rw [two_zero,add_zero]; exact adjust _ _

/-- A path starts at a prescribed bit; each edge adds a prescribed increment. -/
def traverse (d : Nat → ZMod 2) (initial : ZMod 2) : Nat → ZMod 2
  | 0 => initial
  | n+1 => traverse d initial n+d n

theorem traverse_eq (d : Nat → ZMod 2) (initial : ZMod 2) (n : Nat) :
    traverse d initial n = initial+∑ i ∈ Finset.range n, d i := by
  induction n with
  | zero => simp [traverse]
  | succ n ih => rw [traverse,ih,Finset.sum_range_succ,add_assoc]

#print axioms two_segment_color_bits
#print axioms traverse_eq

end DensePrime.PathBitBalance

