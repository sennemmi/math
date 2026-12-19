import FullBlocks
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.Permutation
import Mathlib.Data.List.OfFn
import Mathlib.Data.Fin.Tuple.Basic

/-! Small prime local matchings. A proposed permutation is checked twice:
the original labels and the translated rows must both be duplicate-free.
The certificate does not assume that the shifts themselves are distinct. -/
namespace Sun34.Small
open Finset

def works {p n : ℕ} (x t : Fin n→ZMod p) (order : List (Fin n)) : Bool :=
  let s := fun i:Fin n => order.getD i.val i
  decide ((List.ofFn s).Nodup ∧ (List.ofFn fun i => x i+t (s i)).Nodup)

private def insertions {α:Type*} (v:α) : List α → List (List α)
  | []=>[[v]]
  | h::l=>(v::h::l)::(insertions v l).map (h::·)
private def orders {α:Type*} : List α → List (List α)
  | []=>[[]]
  | h::l=>(orders l).flatMap (insertions h)

def trial {p n : ℕ} (x t : Fin n→ZMod p) : Bool :=
  (orders (List.finRange n)).any (works x t)

theorem sound {p n : ℕ} {x t : Fin n→ZMod p} (h : trial x t = true) :
    ∃ σ : Equiv.Perm (Fin n), Function.Injective fun i=>x i+t (σ i) := by
  obtain ⟨l,_,ok⟩ := List.any_eq_true.mp h
  let s := fun i:Fin n=>l.getD i.val i
  have both : (List.ofFn s).Nodup ∧ (List.ofFn fun i=>x i+t (s i)).Nodup := of_decide_eq_true ok
  exact ⟨Equiv.ofBijective s (Finite.injective_iff_bijective.mp (List.nodup_ofFn.mp both.1)),
    List.nodup_ofFn.mp both.2⟩

def normalized (p k : ℕ) : Prop :=
  ∀ x t : Fin k→ZMod p, (List.ofFn (Fin.cons 0 x)).Nodup →
    trial (Fin.cons 0 x) (Fin.cons 0 t)=true

theorem lift {p k : ℕ} (h : normalized p k) (x t : Fin (k+1)→ZMod p) (hx : Function.Injective x) :
    ∃ σ : Equiv.Perm (Fin (k+1)), Function.Injective fun i=>x i+t (σ i) := by
  let xx := fun i=>x i-x 0
  let tt := fun i=>t i-t 0
  have ex : Fin.cons 0 (fun i=>xx i.succ)=xx := by ext i; refine Fin.cases ?_ (fun j=>?_) i <;> simp [xx]
  have et : Fin.cons 0 (fun i=>tt i.succ)=tt := by ext i; refine Fin.cases ?_ (fun j=>?_) i <;> simp [tt]
  have inj : Function.Injective xx := fun i j e => hx (sub_left_inj.mp e)
  have cert := h (fun i=>xx i.succ) (fun i=>tt i.succ) (by rw [ex]; exact List.nodup_ofFn.mpr inj)
  rw [ex,et] at cert
  obtain ⟨σ,hσ⟩ := sound cert
  refine ⟨σ,fun {i j} eq=>hσ ?_⟩
  change (x i-x 0)+(t (σ i)-t 0)=(x j-x 0)+(t (σ j)-t 0)
  change x i+t (σ i)=x j+t (σ j) at eq
  calc _ = (x i+t (σ i))-(x 0+t 0) := by abel
       _ = (x j+t (σ j))-(x 0+t 0) := by rw [eq]
       _ = _ := by abel

theorem zero {p : ℕ} (x t : Fin 0→ZMod p) :
    ∃ σ : Equiv.Perm (Fin 0), Function.Injective fun i=>x i+t (σ i) :=
  ⟨Equiv.refl _,fun _ _ _=>Subsingleton.elim _ _⟩

set_option maxRecDepth 100000
set_option maxHeartbeats 12000000

theorem norm3_0 : normalized 3 0 := by unfold normalized; decide +kernel
theorem norm3_1 : normalized 3 1 := by unfold normalized; decide +kernel
theorem norm5_0 : normalized 5 0 := by unfold normalized; decide +kernel
theorem norm5_1 : normalized 5 1 := by unfold normalized; decide +kernel
theorem norm5_2 : normalized 5 2 := by unfold normalized; decide +kernel
#print axioms lift
end Sun34.Small