import CGenDAGRoot
import IntegerDAG
import Mathlib.Tactic

/-! Postorder certificate rules with anchored reindexing and protected
nonzero rows. All arithmetic transports are over Z, not over a field.
Relabelling acts at the level of a homomorphism into the arbitrary group. -/
namespace Sun34.PaperC.DAG
open Function
open Sun34.DAG (combo Holds)
variable {V G : Type*} [AddCommGroup V] [AddCommGroup G] {n : Nat}

def Clean (f : V →+ G) (forbidden : List V) : Prop := ∀ r∈forbidden, f r≠0

def Reject (u v : Fin n → V) (forbid rs : List V) (G : Type*) [AddCommGroup G] : Prop :=
  ∀ f : V →+ G, Holds f rs → Clean f forbid → ¬EitherMatch (f ∘ u) (f ∘ v) → False

theorem terminal (u v : Fin n → V) (forbid rs : List V) (w : V) (z : List ℤ)
    (bad : w∈forbid) (eq : combo z rs=w) : Reject u v forbid rs G := by
  intro f holds no _
  exact no _ bad (eq ▸ Sun34.DAG.combo_zero f z rs holds)

theorem castRows (u v : Fin n → V) (forbid rs : List V) (z : List (List ℤ)) {target : List V}
    (equal : z.map (fun w=>combo w rs)=target) (child : Reject u v forbid target G) :
    Reject u v forbid rs G := by
  intro f holds no bad
  apply child f _ no bad
  intro r hr
  rw [←equal] at hr
  obtain ⟨w,_,rfl⟩:=List.mem_map.mp hr
  exact Sun34.DAG.combo_zero f w rs holds

theorem branch (u v : Fin n → V) (forbid rs : List V) (s : Bool) (p : Equiv.Perm (Fin n))
    (kids : ∀ i j, i<j → Reject u v forbid (Sun34.DAG.coll u v s p i j::rs) G) :
    Reject u v forbid rs G := by
  intro f holds no bad
  let d (i:Fin n):=value s (f (u i)) (f (v (p i)))
  have fail : ¬Injective d := by
    intro yes
    apply bad
    cases s with
    | false => exact Or.inl ⟨p,yes⟩
    | true => exact Or.inr ⟨p,yes⟩
  simp only [Injective,not_forall] at fail
  obtain ⟨i,j,eq,ne⟩:=fail
  have go (x y : Fin n) (lt : x<y) (hit : d x=d y) : False := by
    apply kids x y lt f _ no bad
    intro r hr
    rcases List.mem_cons.mp hr with rfl|h
    · cases s <;> simpa [Sun34.DAG.coll,d,value,sub_eq_zero] using hit
    · exact holds _ h
  rcases lt_or_gt_of_ne ne with h|h
  · exact go i j h eq
  · exact go j i h eq.symm

private theorem shift_match {I : Type*} {a b : I→G} (a0 b0 : G) (s : Bool)
    (e : Matches (fun i=>a i-a0) (fun i=>b i-b0) s) : Matches a b s := by
  rcases e with ⟨p,h⟩
  refine ⟨p,fun i j hit=>h ?_⟩
  have split (x y:G) : value s (x-a0) (y-b0)=value s x y-value s a0 b0 := by
    cases s <;> simp [value] <;> abel
  simpa only [split,hit]

theorem symmetry (u v : Fin n → V) (forbid rs target : List V) (e : Equiv.Perm (Fin n))
    (T : V →+ V) (x0 y0 : V) (hu : ∀ i, T (u i)=u (e i)-x0) (hv : ∀ i, T (v i)=v (e i)-y0)
    (protectedRows : ∀ x∈forbid, T x∈forbid ∨ -(T x)∈forbid)
    (coeff : List (List ℤ)) (roweq : target.map T=coeff.map (fun c=>combo c rs))
    (child : Reject u v forbid target G) : Reject u v forbid rs G := by
  intro f holds clean failed
  apply child (f.comp T)
  · intro x hx
    have mem : T x∈target.map T := List.mem_map_of_mem hx
    rw [roweq] at mem
    obtain ⟨z,_,hz⟩:=List.mem_map.mp mem
    change f (T x)=0
    rw [←hz]
    exact Sun34.DAG.combo_zero f z rs holds
  · intro x hx z
    change f (T x)=0 at z
    rcases protectedRows x hx with h|h
    · exact clean _ h z
    · exact clean _ h (by simp [z])
  · intro yes
    have eqa : f.comp T ∘ u = fun i=> f (u (e i))-f x0 := by funext i; simp [Function.comp_apply,hu]
    have eqb : f.comp T ∘ v = fun i=> f (v (e i))-f y0 := by funext i; simp [Function.comp_apply,hv]
    rw [eqa,eqb] at yes
    apply failed
    rcases yes with yes|yes
    · apply Or.inl
      apply (relabel false (f ∘ u) (f ∘ v) e e).mp
      exact shift_match (f x0) (f y0) false yes
    · apply Or.inr
      apply (relabel true (f ∘ u) (f ∘ v) e e).mp
      exact shift_match (f x0) (f y0) true yes

#print axioms terminal
#print axioms castRows
#print axioms branch
#print axioms symmetry
end Sun34.PaperC.DAG
