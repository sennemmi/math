import ElementaryFour
import Mathlib.Algebra.Group.Equiv.Basic
/-! Label-to-row formulation, with an explicit row assignment. A padded row
can be deleted by a single translation of a complete table. -/
namespace Sun34.Elementary
open Function Finset
variable {G I J K V:Type*} [AddCommGroup G] [AddCommGroup V]
def Fits (S:Set G) (t:I→G) : Prop :=
  ∃ l:I→G, Injective l ∧ (∀ i,l i∈S) ∧ Injective fun i=>l i+t i

theorem Fits.mapIndex {S:Set G} {t:I→G} (h:Fits S t) (e:J↪I) : Fits S (t∘e) := by
  obtain ⟨l,hl,mem,out'⟩:=h
  exact ⟨l∘e,hl.comp e.injective,fun j=>mem _,out'.comp e.injective⟩

theorem Fits.fromMatch [Fintype I] (x t:I→G) (hx:Injective x) (h:RowMatch x t):
    Fits (Set.range x) t := by
  obtain ⟨s,hs⟩:=h
  refine ⟨x∘s.symm,hx.comp s.symm.injective,fun i=>⟨s.symm i,rfl⟩,?_⟩
  intro i j eq
  apply s.symm.injective
  apply hs
  simpa only [Equiv.apply_symm_apply,Function.comp_apply] using eq

theorem Fits.toMatch [Fintype I] {x t:I→G} (hx:Injective x)
    (h:Fits (Set.range x) t) : RowMatch x t := by
  classical
  obtain ⟨l,hl,mem,out'⟩:=h
  choose u hu using mem
  have hi : Injective u := fun i j e=>hl ((hu i).symm.trans ((congrArg x e).trans (hu j)))
  let e := Equiv.ofBijective u (Finite.injective_iff_bijective.mp hi)
  refine ⟨e.symm,?_⟩
  intro i j eq
  apply e.symm.injective
  apply out'
  have he (z:I) : l (e.symm z)=x z := (hu _).symm.trans (congrArg x (e.apply_symm_apply z))
  simpa only [he] using eq

/-- Translation/deletion. One additional tagged shift at k can be placed at
any prescribed missing row u of the group; all other tags avoid u. -/
theorem Fits.delete {t:I→G} (h:Fits Set.univ t) (k:I) (u:G)
    (e:J↪I) (skip:∀ j,e j≠k) : Fits {v:G|v≠u} (t∘e) := by
  obtain ⟨l,hl,_,out'⟩:=h
  let c:=u-l k
  refine ⟨fun j=>c+l (e j),fun i j eq=>e.injective (hl (add_left_cancel eq)),?_,?_⟩
  · intro j; change c+l (e j)≠u
    intro eq
    have eu:c+l k=u := by simp [c]
    exact skip j (hl (add_left_cancel (eq.trans eu.symm)))
  · intro i j eq; apply e.injective; apply out'
    apply add_left_cancel (a:=c); simpa only [add_assoc,Function.comp_apply] using eq

theorem Fits.monotone {S T:Set G} {t:I→G} (h:Fits S t) (s:S⊆T) : Fits T t := by
  obtain ⟨l,hl,mem,out'⟩:=h; exact ⟨l,hl,fun i=>s (mem i),out'⟩

/-- Lift a matching modulo a line: give both elements of each line the same
shift. The first coordinate separates lines, the second their members. -/
theorem Fits.double (e:G≃+V×ZMod 2) {S:Set V} (shift:I→G)
    (h:Fits S (fun i=>(e (shift i)).1)) :
    Fits {x:G|(e x).1∈S} (fun z:I×ZMod 2=>shift z.1) := by
  obtain ⟨l,hl,mem,out'⟩:=h
  let row (z:I×ZMod 2) := e.symm (l z.1,z.2)
  have inj : Injective row := by
    intro a b eq
    have v:=e.symm.injective eq
    exact Prod.ext (hl (congrArg (fun p:V×ZMod 2=>p.1) v)) (congrArg (fun p:V×ZMod 2=>p.2) v)
  refine ⟨row,inj,fun z=>by change (e (e.symm _)).1∈S; simpa only [e.apply_symm_apply] using mem z.1,?_⟩
  rintro ⟨i,a⟩ ⟨j,b⟩ eq
  have p := congrArg (fun v:G=>(e v).1) eq
  have ij : i=j := out' (by simpa only [row,map_add, e.apply_symm_apply,Prod.fst_add] using p)
  subst j
  exact inj (add_right_cancel eq)

#print axioms Fits.toMatch
#print axioms Fits.delete
#print axioms Fits.double
end Sun34.Elementary