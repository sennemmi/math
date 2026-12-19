import CGenComponents
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic

/-! Uniformly occupied doubling fibres: lift an actual orientation on a fixed
quotient without changing its sign, at arbitrary fibre multiplicity. -/
namespace Sun34.PaperC.Fibres
open Function
open Components (Fiber parts)
universe u v
variable {A B I J G Q : Type*} [AddCommGroup G] [AddCommGroup Q]

def fiberEquiv (ta : A → I) (tb : B → J) (e : I ≃ J)
    (p : ∀ i, Fiber ta i ≃ Fiber tb (e i)) : A ≃ B :=
  (parts ta).trans ((Equiv.sigmaCongr e p).trans (parts tb).symm)

theorem corresponding (ta : A → I) (tb : B → J) (e : I ≃ J)
    (p : ∀ i, Fiber ta i ≃ Fiber tb (e i)) (x:A) :
    tb (fiberEquiv ta tb e p x)=e (ta x) := (p (ta x) ⟨x,rfl⟩).property

theorem lift_one (q : G →+ Q) (killed : ∀ x y : G, q x=q y → x+x=y+y)
    (ta : A → I) (tb : B → J) (a : A → G) (b : B → G) (x : I → Q) (y : J → Q)
    (ha : Injective a) (hb : Injective b)
    (qa : ∀ i, q (a i)=x (ta i)) (qb : ∀ j, q (b j)=y (tb j))
    (e : I ≃ J) (p : ∀ i, Fiber ta i ≃ Fiber tb (e i)) (s : Bool)
    (good : Injective fun i => value s (x i) (y (e i))) :
    Injective fun i : A => value s (a i) (b (fiberEquiv ta tb e p i)) := by
  let z:=fiberEquiv ta tb e p
  have tz := corresponding ta tb e p
  intro i j h
  have projected (k:A) : q (value s (a k) (b (z k))) = value s (x (ta k)) (y (e (ta k))) := by
    cases s <;> simp [value,map_add,qa,qb,z,tz]
  have hit := congrArg q h
  rw [projected i,projected j] at hit
  have tt : ta i=ta j := good hit
  cases s with
  | false =>
    have be : b (z i)+b (z i)=b (z j)+b (z j) := killed _ _ (by simp [qb,z,tz,tt])
    apply ha
    change a i+(b (z i)+b (z i))=a j+(b (z j)+b (z j)) at h
    rw [be] at h
    exact add_right_cancel h
  | true =>
    have ae : a i+a i=a j+a j := killed _ _ (by simp [qa,tt])
    apply z.injective
    apply hb
    change (a i+a i)+b (z i)=(a j+a j)+b (z j) at h
    rw [ae] at h
    exact add_left_cancel h

/-- An arbitrary quotient matching lifts under uniform fibre cardinalities; the
sets of labels are not reduced to distinct shifted values. -/
theorem lift_uniform [Fintype A] [Fintype B] (q : G →+ Q)
    (killed : ∀ x y : G, q x=q y → x+x=y+y)
    (ta : A → I) (tb : B → J) (a : A → G) (b : B → G) (x : I → Q) (y : J → Q)
    (ha : Injective a) (hb : Injective b)
    (qa : ∀ i, q (a i)=x (ta i)) (qb : ∀ j, q (b j)=y (tb j))
    (m : Nat) (ca : ∀ i, Nat.card (Fiber ta i)=m) (cb : ∀ j, Nat.card (Fiber tb j)=m)
    (e : I ≃ J) (s : Bool) (good : Injective fun i => value s (x i) (y (e i))) :
    ∃ z : A ≃ B, Injective fun i => value s (a i) (b (z i)) := by
  classical
  let p (i:I) : Fiber ta i ≃ Fiber tb (e i) := Fintype.equivOfCardEq
    (by simpa only [Nat.card_eq_fintype_card] using (ca i).trans (cb (e i)).symm)
  exact ⟨_, lift_one q killed ta tb a b x y ha hb qa qb e p s good⟩

#print axioms lift_one
#print axioms lift_uniform
end Sun34.PaperC.Fibres
