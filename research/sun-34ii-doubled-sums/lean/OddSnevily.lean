import TorsionTwo
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Group.Nat.Even

/-! The external theorem is only Arsovski's published theorem for finite
odd-order groups, **not** a result assumed for all infinite groups. The
finite reduction for any group with injective doubling is internal. -/
namespace Sun34.OddPart
open Finset
open scoped DirectSum

def FiniteOddSnevily : Prop :=
  ∀ (T : Type) [AddCommGroup T] [Fintype T], Odd (Fintype.card T) →
    ∀ (n : ℕ) (x y : Fin n→T), Function.Injective x → Function.Injective y →
    ∃ σ : Equiv.Perm (Fin n), Function.Injective fun i => x i+y (σ i)

variable {G :Type*} [AddCommGroup G]

private theorem finite_odd {T : Type*} [AddCommGroup T] [Fintype T]
    (null : ∀ t:T,t+t=0 → t=0) : Odd (Fintype.card T) := by
  by_contra hn
  have hd : 2∣Fintype.card T := by
    rw [←even_iff_two_dvd]; exact Nat.not_odd_iff_even.mp hn
  obtain ⟨x,hx⟩ := exists_prime_addOrderOf_dvd_card (G:=T) 2 hd
  have xx : x+x=0 := by simpa [←two_nsmul,hx] using addOrderOf_nsmul_eq_zero x
  have z := null x xx
  simpa [z] using hx

private theorem fg (hS : FiniteOddSnevily) [AddGroup.FG G]
    (null : ∀ t:G,t+t=0 → t=0) {n:ℕ} (x y:Fin n→G) (hx:Function.Injective x) (hy:Function.Injective y) :
    ∃ σ : Equiv.Perm (Fin n), Function.Injective fun i=>x i+y (σ i) := by
  classical
  obtain ⟨r,ι,fι,p,hp,k,⟨e⟩⟩ := AddCommGroup.equiv_free_prod_directSum_zmod G
  letI : Fintype ι := fι
  letI (i : ι) : NeZero (p i ^ k i) := ⟨pow_ne_zero _ (hp i).ne_zero⟩
  let T := ⨁ i : ι,ZMod (p i ^ k i)
  letI : Finite T := Finite.of_equiv _ DFinsupp.equivFunOnFintype.symm
  letI : Fintype T := Fintype.ofFinite T
  have hT : Odd (Fintype.card T) := finite_odd (by
    intro t ht
    let g := e.symm (0,t)
    have hg : g+g=0 := by apply e.injective; simp [g,ht]
    have hh := congrArg (fun x=>(e x).2) (null g hg)
    simpa [g] using hh)
  let dist (a : Fin n→G) (z : Fin n×Fin n×Fin r) := ((e (a z.2.1)).1 z.2.2-(e (a z.1)).1 z.2.2).natAbs
  let S := univ.sup (fun z => max (dist x z) (dist y z))
  let M := 2*S+1
  letI : NeZero M := ⟨by dsimp [M]; omega⟩
  let f : G →+ ((Fin r→ZMod M)×T) := {
    toFun := fun z => (fun j => ((e z).1 j : ZMod M),(e z).2)
    map_zero' := by ext <;> simp
    map_add' := by
      intro a b
      apply Prod.ext
      · funext j; simp
      · simp }
  have en (a : Fin n→G) (inj : Function.Injective a) (h : ∀ z,dist a z≤S) :
      Function.Injective (f∘a) := by
    intro i j he
    apply inj; apply e.injective
    refine Prod.ext ?_ (congrArg (fun z : (Fin r→ZMod M)×T => z.2) he)
    ext l
    have me : (((e (a i)).1 l : ℤ) : ZMod M)=(((e (a j)).1 l : ℤ) : ZMod M) := congrFun (congrArg Prod.fst he) l
    have lim := h (i,j,l)
    have lim' : ((e (a j)).1 l-(e (a i)).1 l).natAbs<(M:ℤ).natAbs := by
      change ((e (a j)).1 l-(e (a i)).1 l).natAbs≤S at lim
      change ((e (a j)).1 l-(e (a i)).1 l).natAbs<M
      dsimp [M]; omega
    exact (sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs
      ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ M).mp me) lim')).symm
  have h1 (z) : dist x z ≤ S := le_trans (le_max_left _ _) (le_sup (f:=fun z=>max (dist x z) (dist y z)) (mem_univ z))
  have h2 (z) : dist y z ≤ S := le_trans (le_max_right _ _) (le_sup (f:=fun z=>max (dist x z) (dist y z)) (mem_univ z))
  have hm : Odd M := ⟨S,by rfl⟩
  have oddD : Odd (Fintype.card ((Fin r→ZMod M)×T)) := by
    simpa [Fintype.card_prod,Fintype.card_fun,ZMod.card] using (show Odd (M^r) from hm.pow).mul hT
  obtain ⟨σ,hσ⟩ := hS _ oddD n (f∘x) (f∘y) (en x hx h1) (en y hy h2)
  exact ⟨σ,fun {i j} he=>hσ (by simpa only [Function.comp_apply,←map_add] using congrArg f he)⟩

theorem arbitrary (hS : FiniteOddSnevily) (null : ∀ t:G,t+t=0 → t=0) {n:ℕ} (x y:Fin n→G)
    (hx:Function.Injective x) (hy:Function.Injective y) :
    ∃ σ : Equiv.Perm (Fin n), Function.Injective fun i=>x i+y (σ i) := by
  classical
  let S := univ.image x ∪ univ.image y
  let H := AddSubgroup.closure (↑S : Set G)
  letI : AddGroup.FG H := inferInstanceAs (AddGroup.FG (AddSubgroup.closure ((S : Finset G) : Set G)))
  let xx (i : Fin n) : H := ⟨x i,AddSubgroup.subset_closure (by simp [S])⟩
  let yy (i : Fin n) : H := ⟨y i,AddSubgroup.subset_closure (by simp [S])⟩
  obtain ⟨σ,hσ⟩ := fg hS (fun z h=>Subtype.ext (null z (congrArg Subtype.val h))) xx yy
    (fun _ _ e=>hx (congrArg Subtype.val e)) (fun _ _ e=>hy (congrArg Subtype.val e))
  exact ⟨σ,fun _ _ eq=>hσ (Subtype.ext eq)⟩

#print axioms arbitrary
end Sun34.OddPart