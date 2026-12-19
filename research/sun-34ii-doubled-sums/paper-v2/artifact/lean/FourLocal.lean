import SmallResidues
import Mathlib.Tactic.IntervalCases

/-! Every 1- or 3-point C₄ row and every non-antipodal 2-point row
accepts arbitrary repeated shifts. The rigid two-point and full four-point
cases consume equal pairs; a full row needs the two pair colours to
agree after doubling. All local checks are kernel-reduced, with labels. -/
namespace Sun34.FourLocal
open Sun34.Small

def Flexible {n:ℕ} (x:Fin n→ZMod 4) : Prop :=
  n=1 ∨ n=3 ∨ (n=2 ∧ ∃ i j,x i+x i≠x j+x j)

private theorem norm1 : normalized 4 0 := by unfold normalized; decide +kernel
private theorem norm3 : normalized 4 2 := by
  set_option maxRecDepth 20000 in
  set_option maxHeartbeats 4000000 in
    unfold normalized; decide +kernel

private theorem case2 (x t : Fin 2→ZMod 4) (hx : Function.Injective x)
    (hd : ∃ i j, x i+x i ≠ x j+x j) :
    ∃ σ : Equiv.Perm (Fin 2), Function.Injective fun i => x i+t (σ i) := by
  apply sound
  exact (by decide +kernel : ∀ x t : Fin 2→ZMod 4, (List.ofFn x).Nodup →
    (∃ i j,x i+x i≠x j+x j) → trial x t=true) x t (List.nodup_ofFn.mpr hx) hd

theorem flexible {n:ℕ} (x t:Fin n→ZMod 4) (hx:Function.Injective x) (h:Flexible x) :
    ∃ σ : Equiv.Perm (Fin n), Function.Injective fun i=>x i+t (σ i) := by
  obtain h|h|⟨h,hd⟩ := h
  · subst n; exact lift norm1 x t hx
  · subst n; exact lift norm3 x t hx
  · subst n; exact case2 x t hx hd

theorem paired {p:ℕ} {n:ℕ} (x t:Fin n→ZMod p) (hx:Function.Injective x)
    (e : ∀ i j,t i=t j) :
    ∃ σ : Equiv.Perm (Fin n),Function.Injective fun i=>x i+t (σ i) :=
  ⟨Equiv.refl _,fun {i j} eq=>hx (add_right_cancel (b:=t j) (by simpa only [Equiv.refl_apply,e i j] using eq))⟩

theorem full (x : Fin 4→ZMod 4) (hx:Function.Injective x) (u v:ZMod 4) (h2:u+u=v+v) :
    ∃ σ : Equiv.Perm (Fin 4),Function.Injective fun i=>x i+(if (σ i).val<2 then u else v) := by
  apply sound (x:=x) (t:=fun i:Fin 4=>if i.val<2 then u else v)
  set_option maxRecDepth 30000 in
  set_option maxHeartbeats 10000000 in
    exact (by decide +kernel : ∀ x : Fin 4→ZMod 4, (List.ofFn x).Nodup →
      ∀ u v:ZMod 4,u+u=v+v → trial x (fun i=>if i.val<2 then u else v)=true)
      x (List.nodup_ofFn.mpr hx) u v h2

#print axioms flexible
#print axioms full
end Sun34.FourLocal