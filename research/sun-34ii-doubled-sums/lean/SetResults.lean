import Basic
import SmallDoubleRange
import CubeStructural
import TwoPrimary
import GaleSnevily
import DifferentialLoad
import Rectangle
import AlonPrime
import SizeFour

/-! User-facing finite-set corollaries. Groups remain arbitrary, with no
global finiteness assumption. The full conjecture for unrestricted n is not
claimed. External results are Prop arguments, never Lean axioms. -/
namespace Sun34
universe u
open Function
variable {G:Type u} [AddCommGroup G]

theorem fromLabelledSets (A B:Finset G) (q:A≃B) (h:EitherMatch (fun a:A=>(a:G)) (fun a=>(q a:G))):
    SetMatch A B := by
  rcases h with h|h
  · obtain ⟨s,hs⟩:=h
    exact ⟨s.trans q,Or.inl hs⟩
  · obtain ⟨s,hs⟩:=h
    exact ⟨s.trans q,Or.inr hs⟩

theorem smallCosetsSets (A B:Finset G) (size:A.card=B.card)
    (H:AddSubgroup G) [Fintype H] (small:Fintype.card H≤5)
    (s t:G) (ha:∀ a∈A,a+a-s∈H) (hb:∀ b∈B,b+b-t∈H):SetMatch A B := by
  classical
  let q:A≃B:=Fintype.equivOfCardEq (by simpa using size)
  apply fromLabelledSets _ _ q
  exact Small.atMostFive _ _ Subtype.val_injective (Subtype.val_injective.comp q.injective)
    H small s t (fun a=>ha a a.property) (fun a=>hb _ (q a).property)

theorem cubeCosetsSets (A B:Finset G) (size:A.card=B.card)
    (H:AddSubgroup G) (e:H→+Geometry.E) (injective:Injective e)
    (s t:G) (ha:∀ a∈A,a+a-s∈H) (hb:∀ b∈B,b+b-t∈H):SetMatch A B := by
  classical
  let q:A≃B:=Fintype.equivOfCardEq (by simpa using size)
  apply fromLabelledSets _ _ q
  exact Elementary.rankThree H e injective _ _ Subtype.val_injective (Subtype.val_injective.comp q.injective)
    s t (fun a=>ha a a.property) (fun a=>hb _ (q a).property)

theorem twoPrimarySets (hS:OddPart.FiniteOddSnevily)
    (noFour:∀ x:G,(x+x)+(x+x)=0→x+x=0)
    (uniqueInvolution:∀ x y:G,x≠0→y≠0→x+x=0→y+y=0→x=y)
    (A B:Finset G) (size:A.card=B.card):SetMatch A B := by
  classical
  let q:A≃B:=Fintype.equivOfCardEq (by simpa using size)
  apply fromLabelledSets _ _ q
  exact Quota.twoPrimary hS noFour uniqueInvolution _ _ Subtype.val_injective (Subtype.val_injective.comp q.injective)
#print axioms smallCosetsSets
#print axioms cubeCosetsSets
#print axioms twoPrimarySets
end Sun34
