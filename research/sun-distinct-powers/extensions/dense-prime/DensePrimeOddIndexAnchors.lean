import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Lean.Elab.Tactic.Omega

/-! Exact two-anchor solution of the odd quotient gluing recurrence.
The formula is a finite backward sum, not an assumed graph completion.
This is the column-anchor algebra, not the full matching union. -/
namespace DensePrime.OddIndexAnchors

private def backwards {G : Type*} [Add G] (f : Nat → G) (last : Nat) (seed : G) : Nat → G
  | 0 => seed
  | n+1 => backwards f last seed n + f (last-(n+1))

private theorem step_back {G : Type*} [Add G] (f : Nat → G) (last : Nat) (seed : G)
    (i : Nat) (hi : i<last) :
    backwards f last seed (last-i)=backwards f last seed (last-(i+1))+f i := by
  have h : last-i=(last-(i+1))+1 := by omega
  conv_lhs => rw [h]
  change backwards f last seed (last-(i+1))+f (last-(last-(i+1)+1)) = _
  rw [show last-(last-(i+1)+1)=i by omega]

/-- The two anchors are the last two positions under multiplication by
m. This explicitly solves the full affine recurrence off those anchors. -/
theorem two_anchors {m : Nat} (hm : 0<m) {G : Type*} [AddCommGroup G]
    (Q : G →+ ZMod (2*m+1)) (A : ZMod (2*m+1) → G) (hA : ∀ j, Q (A j)=j)
    (s z₁ z₂ : G) (hs : Q s=0) (hz₁ : Q z₁=0) (hz₂ : Q z₂=0) :
    ∃ B : ZMod (2*m+1) → G,
      (∀ j, Q (B j)=j) ∧ B ((m:ZMod (2*m+1))+1)=z₁-A (m:ZMod (2*m+1)) ∧
      B 1=z₂-A (-1) ∧
      ∀ j, j≠1 → j≠(m:ZMod (2*m+1))+1 →
        B j=B (j+m)+A (j+m)-A (j-1)+s := by
  let g := 2*m+1
  letI : NeZero g := ⟨by dsimp [g]; omega⟩
  let I : Nat → ZMod g := fun i => (i:ZMod g)*(m:ZMod g)
  let L : Nat := g-2
  have hgm : (2:ZMod g)*(m:ZMod g)+1=0 := by
    have h := ZMod.natCast_self g
    change (((2*m+1:Nat):ZMod g))=0 at h
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat] using h
  have hinv : (-2:ZMod g)*(m:ZMod g)=1 := by linear_combination -hgm
  have hI (i : Nat) : I (i+1)=I i+(m:ZMod g) := by simp only [I,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
  have hLast : I L=1 := by
    have he : L+2=g := by dsimp [L,g]; omega
    have h := congrArg (fun n : Nat => (n:ZMod g)) he
    simp only [Nat.cast_add,Nat.cast_ofNat,ZMod.natCast_self] at h
    unfold I
    linear_combination (m:ZMod g)*h+hinv
  have hlast₁ : I (g-1)=(m:ZMod g)+1 := by
    have he : g-1=L+1 := by dsimp [L,g]; omega
    rw [he,hI,hLast,add_comm]
  let seed := z₂-A (-1)
  let final := z₁-A (m:ZMod g)
  let f : Nat → G := fun i => A (I (i+1))-A (I i-1)+s
  have hseed : Q seed=I L := by rw [hLast]; simp [seed,hz₂,hA]
  have hfinal : Q final=I (g-1) := by
    rw [hlast₁]
    simp only [final,map_sub,hz₁,hA,zero_sub]
    linear_combination -hgm
  have hf (i : Nat) : Q (f i)=I i-I (i+1) := by
    simp only [f,map_add,map_sub,hA,hs,add_zero,hI]
    linear_combination hgm
  have hb : ∀ t : Nat, t≤L → Q (backwards f L seed t)=I (L-t) := by
    intro t
    induction t with
    | zero => intro _; simpa [backwards] using hseed
    | succ t ih =>
      intro ht
      have e : L-(t+1)+1=L-t := by omega
      simp only [backwards,map_add,ih (by omega),hf,e]
      abel
  let J : ZMod g → Nat := fun j => ((-2:ZMod g)*j).val
  have hJi (j : ZMod g) : J j<g := ZMod.val_lt _
  have hIJ (j : ZMod g) : I (J j)=j := by
    change (( ((-2:ZMod g)*j).val : Nat) : ZMod g)*(m:ZMod g)=j
    rw [ZMod.natCast_zmod_val,mul_right_comm,hinv,one_mul]
  have hJI (i : Nat) (hi : i<g) : J (I i)=i := by
    change ((-2:ZMod g)*((i:ZMod g)*(m:ZMod g))).val=i
    rw [mul_comm (i:ZMod g),←mul_assoc,hinv,one_mul,ZMod.val_natCast_of_lt hi]
  let B : ZMod g → G := fun j => if J j=g-1 then final else backwards f L seed (L-J j)
  refine ⟨B,?_,?_,?_,?_⟩
  · intro j
    by_cases hj : J j=g-1
    · change Q (if J j=g-1 then final else backwards f L seed (L-J j))=j
      rw [if_pos hj,hfinal,←hj,hIJ]
    · have hz : L-(L-J j)=J j := by have := hJi j; dsimp [L,g] at *; omega
      change Q (if J j=g-1 then final else backwards f L seed (L-J j))=j
      rw [if_neg hj,hb _ (by omega),hz,hIJ]
  · have hi : J ((m:ZMod g)+1)=g-1 := by
      rw [← hlast₁]
      exact hJI _ (by dsimp [g]; omega)
    simp [B,hi,final]
  · have hi : J 1=L := by rw [←hLast]; exact hJI _ (by dsimp [L,g]; omega)
    have hne : L≠g-1 := by dsimp [L,g]; omega
    simp [B,hi,hne,backwards,seed]
  · intro j h1 h2
    let i := J j
    have hi : i<g := hJi j
    have hi₁ : i≠L := by intro e; apply h1; rw [←hIJ j]; exact congrArg I e |>.trans hLast
    have hi₂ : i≠g-1 := by intro e; apply h2; rw [←hIJ j]; exact congrArg I e |>.trans hlast₁
    have hil : i<L := by dsimp [L,g] at *; omega
    have hnext : j+(m:ZMod g)=I (i+1) := by rw [hI,hIJ]
    have hjNext : J (j+(m:ZMod g))=i+1 := by rw [hnext,hJI]; dsimp [L] at hil; omega
    have hn : i+1≠g-1 := by dsimp [L] at hil; omega
    change B j=B (j+(m:ZMod g))+A (j+(m:ZMod g))-A (j-1)+s
    have hB₀ : B j=backwards f L seed (L-i) := by simp [B,i,hi₂]
    have hB₁ : B (j+(m:ZMod g))=backwards f L seed (L-(i+1)) := by simp [B,hjNext,hn]
    rw [hB₀,hB₁,step_back f L seed i hil]
    simp only [f,←hnext,i,hIJ]
    abel

#print axioms two_anchors

end DensePrime.OddIndexAnchors
