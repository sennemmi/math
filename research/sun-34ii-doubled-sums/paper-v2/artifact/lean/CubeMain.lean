import CubeCertificates
import CubeEncoding
import PairedGlobal
import Mathlib.Data.ZMod.Basic

namespace Sun34.Cube
open Paired

theorem encoded {n : ℕ} (x t : Fin n→ℕ) (hx : Function.Injective x)
    (xb : ∀ i,x i<8) (tb : ∀ i,t i<8)
    (pairs : ∀ j : Fin (n/2),t (Pairs.pos j 0)=t (Pairs.pos j 1)) : Match x t := by
  obtain ⟨b,k,hk,hs⟩ := color_model t tb pairs
  obtain ⟨m,e,he⟩ := row_model x hx xb
  have len : n=(rows m.val).length := by simpa using Fintype.card_congr e
  let e' := ListQuota.resize len
  have c := certificates m k (by rw [←len]; exact hk)
  apply translate b
  exact transport e e' he (fun i => hs i) c

/-- A subgroup embedding suffices: this includes rank two and rank three. -/
structure Code (H : Type*) [AddCommGroup H] where
  toNat : H→ℕ
  injective : Function.Injective toNat
  bound : ∀ x,toNat x<8
  map_add : ∀ x y,toNat (x+y)=toNat x ^^^ toNat y

theorem local_of_code {H : Type*} [AddCommGroup H] (c : Code H) : Local H := by
  intro n x t hx hp
  obtain ⟨σ,hσ⟩ := encoded (c.toNat ∘ x) (c.toNat ∘ t) (c.injective.comp hx)
    (fun _=>c.bound _) (fun _=>c.bound _) (fun j=>congrArg c.toNat (hp j))
  refine ⟨σ,fun {i j} e => hσ ?_⟩
  simpa only [Function.comp_apply,← c.map_add] using congrArg c.toNat e

abbrev E3 := Fin 3→ZMod 2

def bits (x : E3) : ℕ := (x 0).val+2*(x 1).val+4*(x 2).val

private theorem bits_inj : ∀ x y : E3, bits x=bits y → x=y := by decide +kernel
private theorem bits_add : ∀ x y : E3, bits (x+y)=bits x ^^^ bits y := by decide +kernel
private theorem bits_lt : ∀ x : E3,bits x<8 := by decide +kernel
theorem global {I G :Type*} [Fintype I] [AddCommGroup G] (H : AddSubgroup G)
    (emb : H→+E3) (hinj : Function.Injective emb)
    (a b : I→G) (ha : Function.Injective a) (hb : Function.Injective b)
    (α β : G) (ca : ∀ i,a i+a i-α∈H) (cb : ∀ i,b i+b i-β∈H) : EitherMatch a b := by
  let c : Code H := ⟨bits∘emb,(fun _ _ e => hinj (bits_inj _ _ e)),
    fun _=>bits_lt _,fun i j=>by simpa only [Function.comp_apply,map_add] using bits_add (emb i) (emb j)⟩
  apply Paired.global_of_local H _ (local_of_code c) a b ha hb α β ca cb
  intro u
  apply hinj; rw [map_add,map_zero]
  ext i; exact (by decide : ∀ z : ZMod 2,z+z=0) _

#print axioms encoded
#print axioms global
end Sun34.Cube