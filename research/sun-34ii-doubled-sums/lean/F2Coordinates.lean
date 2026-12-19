import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Ring

/-! The seven binary coordinate charts: these fixed identities are for
linear algebra only, and have no matching instances in their statements. -/
namespace Sun34.Geometry
abbrev V := ZMod 2 × ZMod 2
abbrev E := Fin 3 → ZMod 2
def dot (d x:E):ZMod 2 := d 0*x 0+d 1*x 1+d 2*x 2
private def chart (dual:Bool) (d x:E): V × ZMod 2 :=
  if dual then
    if d 0≠0 then ((x 1,x 2),dot d x)
    else if d 1≠0 then ((x 0,x 2),dot d x) else ((x 0,x 1),dot d x)
  else if d 0≠0 then ((x 1+d 1*x 0,x 2+d 2*x 0),x 0)
    else if d 1≠0 then ((x 0+d 0*x 1,x 2+d 2*x 1),x 1)
    else ((x 0+d 0*x 2,x 1+d 1*x 2),x 2)

private theorem basis_add : ∀ b d x y,chart b d (x+y)=chart b d x+chart b d y := by decide +kernel
private theorem basis_zero : ∀ b d,chart b d 0=0 := by decide +kernel
private theorem basis_inj : ∀ b d,d≠0→∀ x y,chart b d x=chart b d y→x=y := by decide +kernel

noncomputable def coord (b:Bool) (d:E) (hd:d≠0) : E≃+V×ZMod 2 := by
  let h:E→+V×ZMod 2:= ⟨⟨chart b d,basis_zero b d⟩,basis_add b d⟩
  exact AddEquiv.ofBijective h ((Fintype.bijective_iff_injective_and_card _).mpr ⟨basis_inj b d hd,by decide⟩)

theorem quotient_axis (d:E) (hd:d≠0) : ((coord false d hd) d).1=0 := by
  change (chart false d d).1=0
  exact (by decide +kernel : ∀ d:E,d≠0→(chart false d d).1=0) _ hd

theorem plane_normal (d x:E) (hd:d≠0) : ((coord true d hd) x).2=dot d x := by
  change (chart true d x).2=_
  simp only [chart,↓reduceIte]; split <;> (first | rfl | (split <;> rfl))

theorem normal_of_two (u v:E) : ∃d:E,d≠0 ∧ dot d u=0 ∧ dot d v=0 := by
  let f (x:E):V := (dot x u,dot x v)
  have ni : ¬Function.Injective f := by
    intro h; have e:=Fintype.card_le_of_injective f h
    exact (by decide : ¬Fintype.card E≤Fintype.card V) e
  unfold Function.Injective at ni
  push_neg at ni
  obtain ⟨x,y,xy,ne⟩:=ni
  refine ⟨x-y,sub_ne_zero.mpr ne,?_,?_⟩
  · have H : dot x u=dot y u := congrArg Prod.fst xy
    have eq : dot (x-y) u=dot x u-dot y u := by dsimp [dot]; ring
    rw [eq,H,sub_self]
  · have H : dot x v=dot y v := congrArg Prod.snd xy
    have eq : dot (x-y) v=dot x v-dot y v := by dsimp [dot]; ring
    rw [eq,H,sub_self]

#print axioms coord
#print axioms quotient_axis
#print axioms normal_of_two
end Sun34.Geometry