import CGenIntegerSymmetry
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.Group.Prod
import Mathlib.Tactic
namespace Sun34.PaperC.Five
open Sun34.PaperC.DAG
open Sun34.DAG (Holds)
open Function
abbrev V := ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ
def u : Fin 5→V := ![(0,0,0,0,0,0,0,0),(1,0,0,0,0,0,0,0),(0,1,0,0,0,0,0,0),(0,0,1,0,0,0,0,0),(0,0,0,1,0,0,0,0)]
def v : Fin 5→V := ![(0,0,0,0,0,0,0,0),(0,0,0,0,1,0,0,0),(0,0,0,0,0,1,0,0),(0,0,0,0,0,0,1,0),(0,0,0,0,0,0,0,1)]
def required : List V := [u 0-u 1,u 0-u 2,u 0-u 3,u 0-u 4,u 1-u 2,u 1-u 3,u 1-u 4,u 2-u 3,u 2-u 4,u 3-u 4,v 0-v 1,v 0-v 2,v 0-v 3,v 0-v 4,v 1-v 2,v 1-v 3,v 1-v 4,v 2-v 3,v 2-v 4,v 3-v 4]

abbrev R (rs : List V) (G : Type*) [AddCommGroup G] := Reject u v required rs G
abbrev origin : List V := [(1,0,0,0,2,0,0,0)]

def ev {A:Type*} [AddCommGroup A] (a b : Fin 5→A) : V →+ A where
  toFun x := x.1 • (a 1 - a 0) + x.2.1 • (a 2 - a 0) + x.2.2.1 • (a 3 - a 0) + x.2.2.2.1 • (a 4 - a 0) + x.2.2.2.2.1 • (b 1 - b 0) + x.2.2.2.2.2.1 • (b 2 - b 0) + x.2.2.2.2.2.2.1 • (b 3 - b 0) + x.2.2.2.2.2.2.2 • (b 4 - b 0)
  map_zero' := by simp
  map_add' := by intro x y; simp [add_zsmul]; abel

theorem ev_u {A:Type*} [AddCommGroup A] (a b : Fin 5→A) (i:Fin 5) : ev a b (u i)=a i-a 0 := by fin_cases i <;> simp [u,ev]
theorem ev_v {A:Type*} [AddCommGroup A] (a b : Fin 5→A) (i:Fin 5) : ev a b (v i)=b i-b 0 := by fin_cases i <;> simp [v,ev]

theorem ten {P : Fin 5→Fin 5→Prop} (h01 : P 0 1) (h02 : P 0 2) (h03 : P 0 3) (h04 : P 0 4) (h12 : P 1 2) (h13 : P 1 3) (h14 : P 1 4) (h23 : P 2 3) (h24 : P 2 4) (h34 : P 3 4) : ∀i j,i<j→P i j := by
  intro i j h; fin_cases i <;> fin_cases j <;> first | assumption | (exfalso; revert h; decide)

def move (p : Equiv.Perm (Fin 5)) : V→+V := ev (u ∘ p) (v ∘ p)
theorem moved_u (p : Equiv.Perm (Fin 5)) (i:Fin 5) : move p (u i)=u (p i)-u (p 0) :=
  ev_u _ _ _
theorem moved_v (p : Equiv.Perm (Fin 5)) (i:Fin 5) : move p (v i)=v (p i)-v (p 0) :=
  ev_v _ _ _

variable {G:Type*} [AddCommGroup G]

theorem f_clean (f:V→+G) (ha:Injective (f ∘ u)) (hb:Injective (f ∘ v)) : Clean f required := by
  intro x inReq
  have au (i j : Fin 5) (ne:i≠j) : f (u i-u j)≠0 := by
    rw [map_sub,sub_ne_zero]; exact fun e=>ne (ha e)
  have bv (i j : Fin 5) (ne:i≠j) : f (v i-v j)≠0 := by
    rw [map_sub,sub_ne_zero]; exact fun e=>ne (hb e)
  simp only [required,List.mem_cons,List.not_mem_nil,or_false] at inReq
  rcases inReq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact au 0 1 (by decide)
  · exact au 0 2 (by decide)
  · exact au 0 3 (by decide)
  · exact au 0 4 (by decide)
  · exact au 1 2 (by decide)
  · exact au 1 3 (by decide)
  · exact au 1 4 (by decide)
  · exact au 2 3 (by decide)
  · exact au 2 4 (by decide)
  · exact au 3 4 (by decide)
  · exact bv 0 1 (by decide)
  · exact bv 0 2 (by decide)
  · exact bv 0 3 (by decide)
  · exact bv 0 4 (by decide)
  · exact bv 1 2 (by decide)
  · exact bv 1 3 (by decide)
  · exact bv 1 4 (by decide)
  · exact bv 2 3 (by decide)
  · exact bv 2 4 (by decide)
  · exact bv 3 4 (by decide)

private theorem lift_match (s : Bool) (a b : Fin 5 → G) (h : Matches ((ev a b) ∘ u) ((ev a b) ∘ v) s) : Matches a b s := by
  obtain ⟨p,hp⟩:=h
  refine ⟨p,fun i j eq=>hp ?_⟩
  simp only [comp_apply,ev_u,ev_v]
  have id (i : Fin 5) : value s (a i-a 0) (b (p i)-b 0) =
      value s (a i) (b (p i)) - value s (a 0) (b 0) := by cases s <;> simp [value] <;> abel
  simp only [id,eq]

theorem fromRoot (proof:R origin G) (a b:Fin 5→G) (ha:Injective a) (hb:Injective b) : EitherMatch a b := by
  classical
  by_contra bad
  have idBad : ¬Injective (fun i=>value false (a i) (b i)) := fun h=>bad (.inl ⟨Equiv.refl _,h⟩)
  simp only [Injective,not_forall] at idBad
  obtain ⟨i,j,same,ne⟩:=idBad
  obtain ⟨p,h0,h1⟩:=position_pair (by decide : (0:Fin 5)≠1) ne
  let a':=a ∘ p
  let b':=b ∘ p
  have id' : a' 0+(b' 0+b' 0)=a' 1+(b' 1+b' 1) := by simpa [a',b',value,h0,h1,comp_apply] using same
  have holds : Holds (ev a' b') origin := by
    intro x hx
    rcases List.mem_singleton.mp hx with rfl
    have h : (a' 1-a' 0)+((b' 1-b' 0)+(b' 1-b' 0))=0 := by
      calc _ = (a' 1+(b' 1+b' 1))-(a' 0+(b' 0+b' 0)) := by abel
           _ = 0 := sub_eq_zero.mpr id'.symm
    simpa [ev,two_zsmul] using h
  have ai : Injective (ev a' b' ∘ u) := by intro i j h; apply (ha.comp p.injective); simpa only [comp_apply,ev_u,sub_left_inj,a'] using h
  have bi : Injective (ev a' b' ∘ v) := by intro i j h; apply (hb.comp p.injective); simpa only [comp_apply,ev_v,sub_left_inj,b'] using h
  refine proof (ev a' b') holds (f_clean _ ai bi) ?_
  intro yes
  apply bad
  rcases yes with z|z
  · exact Or.inl ((relabel false a b p p).mp (lift_match false a' b' z))
  · exact Or.inr ((relabel true a b p p).mp (lift_match true a' b' z))

#print axioms fromRoot
end Sun34.PaperC.Five
