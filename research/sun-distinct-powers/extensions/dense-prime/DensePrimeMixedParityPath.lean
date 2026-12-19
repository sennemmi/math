import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Lean.Elab.Tactic.Omega

/-! Alternating Hamilton arithmetic on the even base cycle. It realizes an
odd first vertex and even last vertex, and its repeated projected colours
cross every interior edge cut. -/

namespace DensePrime.MixedParityPath

def vertex (m a b j : Nat) : Nat :=
  if j%2 = 0 then 2*((b+j/2)%m)+1 else 2*((a+1+j/2)%m)

private theorem shift_inj {m c u v : Nat} (hu : u<m) (hv : v<m)
    (he : (c+u)%m = (c+v)%m) : u=v := by
  have h : Nat.ModEq m u v := Nat.ModEq.add_left_cancel' c he
  change u%m = v%m at h
  simpa [Nat.mod_eq_of_lt hu,Nat.mod_eq_of_lt hv] using h

theorem vertex_lt {m a b j : Nat} (hm : 0<m) : vertex m a b j < 2*m := by
  unfold vertex
  split
  · have := Nat.mod_lt (b+j/2) hm
    omega
  · have := Nat.mod_lt (a+1+j/2) hm
    omega

theorem vertices_injective {m a b j k : Nat} (hj : j<2*m) (hk : k<2*m)
    (he : vertex m a b j = vertex m a b k) : j=k := by
  have hj' : j/2<m := by omega
  have hk' : k/2<m := by omega
  by_cases h₁ : j%2=0 <;> by_cases h₂ : k%2=0
  · simp only [vertex,if_pos h₁,if_pos h₂] at he
    have h : j/2=k/2 := shift_inj hj' hk' (show (b+j/2)%m=(b+k/2)%m by omega)
    omega
  · simp only [vertex,if_pos h₁,if_neg h₂] at he
    omega
  · simp only [vertex,if_neg h₁,if_pos h₂] at he
    omega
  · simp only [vertex,if_neg h₁,if_neg h₂] at he
    have h : j/2=k/2 := shift_inj hj' hk' (show (a+1+j/2)%m=(a+1+k/2)%m by omega)
    omega

def path (m a b : Nat) (i : Fin (2*m)) : Fin (2*m) :=
  ⟨vertex m a b i.val, vertex_lt (by have := i.isLt; omega)⟩

/-- Every base vertex appears exactly once. -/
theorem path_bijective (m a b : Nat) : Function.Bijective (path m a b) := by
  have hinj : Function.Injective (path m a b) := by
    intro i j he
    exact Fin.ext (vertices_injective i.isLt j.isLt (congrArg Fin.val he))
  exact ⟨hinj,Finite.surjective_of_injective hinj⟩

theorem endpoints {m a b : Nat} (hm : 0<m) :
    vertex m a b 0 = 2*(b%m)+1 ∧ vertex m a b (2*m-1)=2*(a%m) := by
  constructor
  · simp [vertex]
  · have hp : (2*m-1)%2 ≠ 0 := by omega
    have hd : (2*m-1)/2 = m-1 := by omega
    have he : a+1+(m-1)=a+m := by omega
    simp only [vertex,if_neg hp,hd,he]
    rw [Nat.add_mod,Nat.mod_self,Nat.add_zero,Nat.mod_mod]

private theorem odd_of_residue {m u v c : Nat} (hm : 0<m) (h : Nat.ModEq m (u+v) c) :
    (2*u+1+2*v)%(2*m) = 2*(c%m)+1 := by
  have hr : c%m<m := Nat.mod_lt _ hm
  have hv : 2*(c%m)+1<2*m := by omega
  have e := (Nat.ModEq.mul_left' 2 (h.trans (Nat.mod_modEq c m).symm)).add_right 1
  change (2*(u+v)+1)%(2*m)=(2*(c%m)+1)%(2*m) at e
  rw [Nat.mod_eq_of_lt hv] at e
  have hu : 2*u+1+2*v=2*(u+v)+1 := by omega
  simpa only [hu] using e

theorem edge_colour {m a b j : Nat} (hm : 0<m) :
    (vertex m a b j+vertex m a b (j+1))%(2*m)=2*((a+b+1+j)%m)+1 := by
  by_cases he : j%2=0
  · have ho : (j+1)%2≠0 := by omega
    simp only [vertex,if_pos he,if_neg ho]
    have ht := (Nat.mod_modEq (b+j/2) m).add (Nat.mod_modEq (a+1+(j+1)/2) m)
    have hu : b+j/2+(a+1+(j+1)/2)=a+b+1+j := by omega
    rw [hu] at ht
    exact odd_of_residue hm ht
  · have ho : (j+1)%2=0 := by omega
    simp only [vertex,if_neg he,if_pos ho]
    rw [add_comm]
    have ht := (Nat.mod_modEq (b+(j+1)/2) m).add (Nat.mod_modEq (a+1+j/2) m)
    have hu : b+(j+1)/2+(a+1+j/2)=a+b+1+j := by omega
    rw [hu] at ht
    exact odd_of_residue hm ht

theorem colour_period {m a b j : Nat} (hm : 0<m) :
    (vertex m a b j + vertex m a b (j+1))%(2*m) =
    (vertex m a b (j+m) + vertex m a b (j+m+1))%(2*m) := by
  rw [edge_colour hm,edge_colour hm,show a+b+1+(j+m)=a+b+1+j+m by omega]
  have hstep (z : Nat) : (z+m)%m = z%m := by
    calc
      (z+m)%m = ((z%m)+(m%m))%m := Nat.add_mod z m m
      _ = z%m := by simp only [Nat.mod_self,Nat.add_zero,Nat.mod_mod]
  rw [hstep]

/-- A repeated colour joins the two nonempty parts at any interior edge cut. -/
theorem a_colour_crosses_every_cut {m a b c : Nat} (hm : 2≤m)
    (hc : 0<c) (hc' : c<2*m-1) :
    ∃ i j, i<c ∧ c≤j ∧ j<2*m-1 ∧
      (vertex m a b i+vertex m a b (i+1))%(2*m) =
      (vertex m a b j+vertex m a b (j+1))%(2*m) := by
  by_cases h : c≤m
  · refine ⟨0,m,hc,h,by omega,?_⟩
    simpa using colour_period (a:=a) (b:=b) (j:=0) (by omega : 0<m)
  · exact ⟨m-2,(m-2)+m,by omega,by omega,by omega,colour_period (by omega)⟩

#print axioms path_bijective
#print axioms endpoints
#print axioms edge_colour
#print axioms a_colour_crosses_every_cut

end DensePrime.MixedParityPath
