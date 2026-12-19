import PrimePartial
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-! Literature boundary: N. Alon, *Additive Latin Transversals*, Theorem 1.2,
https://web.math.princeton.edu/~nalon/PDFS/alt2.pdf, p. 1.
The hypothesis allows repeated shifts but strictly less than p labels. It is
an explicit parameter, not a new axiom. The full p-point rows are handled
separately via an antipodal pairing between full cosets. -/
namespace Sun34.Alon
def Theorem12 : Prop :=
  ∀ (p:ℕ),Nat.Prime p→∀(n:ℕ),n<p→∀(x t:Fin n→ZMod p),Function.Injective x→
    ∃σ:Equiv.Perm (Fin n),Function.Injective fun i=>t i+x (σ i)

theorem commonPrime (hAlon:Theorem12) {I G:Type*} [Fintype I] [AddCommGroup G]
    (H:AddSubgroup G) [Fintype H] (p:ℕ) (hp:Nat.Prime p) (size:Fintype.card H=p)
    (a b:I→G) (ha:Function.Injective a) (hb:Function.Injective b)
    (α β:G) (ca:∀i,a i+a i-α∈H) (cb:∀i,b i+b i-β∈H): EitherMatch a b := by
  classical
  letI : Fact (Nat.Prime p):=⟨hp⟩
  let e:H≃+ZMod p := addEquivOfPrimeCardEq (p:=p) (by simpa [Nat.card_eq_fintype_card] using size) (by simp [Nat.card_eq_fintype_card])
  apply Full.global_of_partial H _ a b ha hb α β ca cb
  intro n hn x t hx
  obtain ⟨σ,hσ⟩:=hAlon p hp n (by simpa only [←size] using hn) (e∘x) (e∘t) (e.injective.comp hx)
  refine ⟨σ.symm,fun {i j} eq=>σ.symm.injective (hσ ?_)⟩
  simpa only [Function.comp_apply,Equiv.apply_symm_apply,add_comm,map_add] using congrArg e eq
#print axioms commonPrime
end Sun34.Alon
