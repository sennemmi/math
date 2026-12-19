import CGenCrossTransfer
import CGenCyclicCover
import Mathlib.GroupTheory.SpecificGroups.Cyclic

namespace Sun34.PaperC.Transfer
open Function
noncomputable section
variable {G I : Type*} [AddCommGroup G]

def scale (m : ℕ) (u : ZMod m) : ZMod m →+ ZMod m where
  toFun z := u*z
  map_zero' := mul_zero _
  map_add' := mul_add _

def Align (m : Nat) : Prop := ∀ x y : ZMod m,
  (∀ k : Fin m, k.val • x = 0 ↔ k.val • y=0) →
  ∃ u v : ZMod m, v*u=1 ∧ u*y=x

theorem align4 : Align 4 := by unfold Align; decide
theorem align6 : Align 6 := by unfold Align; decide
theorem align8 : Align 8 := by unfold Align; decide

theorem align_embeddings (m : Nat) (ok : Align m) (K L : AddSubgroup G)
    [IsAddCyclic (K ⊓ L : AddSubgroup G)] (φ : K →+ ZMod m) (ψ : L →+ ZMod m)
    (iφ : Injective φ) (iψ : Injective ψ) :
    ∃ ψ' : L →+ ZMod m, Injective ψ' ∧ ∀ x : K, ∀ y : L, (x:G)=(y:G) → φ x=ψ' y := by
  let J := (K ⊓ L : AddSubgroup G)
  let a : J →+ K := AddSubgroup.inclusion inf_le_left
  let b : J →+ L := AddSubgroup.inclusion inf_le_right
  let f := φ.comp a
  let t := ψ.comp b
  have ia : Injective a := fun _ _ h => Subtype.ext (congrArg (fun z : K => (z:G)) h)
  have ib : Injective b := fun _ _ h => Subtype.ext (congrArg (fun z : L => (z:G)) h)
  have fi : Injective f := iφ.comp ia
  have ti : Injective t := iψ.comp ib
  obtain ⟨g,hg⟩ := IsAddCyclic.exists_generator (α:=J)
  have hsame (k : Fin m) : k.val • f g = 0 ↔ k.val • t g = 0 := by
    rw [←map_nsmul,←map_nsmul]
    constructor
    · intro h; rw [fi (h.trans f.map_zero.symm),t.map_zero]
    · intro h; rw [ti (h.trans t.map_zero.symm),f.map_zero]
  obtain ⟨u,v,vinv,ug⟩ := ok (f g) (t g) hsame
  let w := scale m u
  have wi : Injective w := by
    intro x y e
    change u*x=u*y at e
    simpa [←mul_assoc,vinv] using congrArg (fun z => v*z) e
  have everywhere (z:J) : f z = (w.comp t) z := by
    obtain ⟨k,hk⟩ := hg z
    change k • g = z at hk
    rw [←hk,map_zsmul,map_zsmul]
    exact congrArg (fun z : ZMod m => k • z) ug.symm
  refine ⟨w.comp ψ,wi.comp iψ,?_⟩
  intro x y e
  let z : J := ⟨(x:G),x.property,by rw [e]; exact y.property⟩
  have h := everywhere z
  have ez : b z = y := Subtype.ext e
  change φ (a z) = w (ψ (b z)) at h
  have ax : a z = x := Subtype.ext rfl
  change φ x = w (ψ y)
  rwa [ax,ez] at h

/-- In elementary two-groups the within-row compatibility needed by the
transfer is automatic, even if the original subgroups intersect. -/
theorem cross_elementary_model {d : ℕ} (a b : I → G) (ha : Injective a) (hb : Injective b)
    (K L : AddSubgroup G) (α β : G)
    (ak : ∀ i, a i+a i-α∈K) (bl : ∀ j, b j+b j-β∈L)
    (φ : K →+ (Fin d → ZMod 2)) (ψ : L →+ (Fin d → ZMod 2))
    (iφ : Injective φ) (iψ : Injective ψ)
    (common : CommonInModel I (productCover (Fin d) (cyclicCover 2))) :
    EitherMatch a b := by
  have killed (z : Fin d → ZMod 2) : z+z=0 := by
    funext i
    change z i+z i=0
    generalize z i=t
    fin_cases t <;> decide
  have kK (x:K) : x+x=0 := iφ (by rw [map_add,killed,map_zero])
  have kL (x:L) : x+x=0 := iψ (by rw [map_add,killed,map_zero])
  apply cross_doubles a b ha hb K L α β ak bl φ ψ iφ iψ _ _ _ common
  · intro x y h
    have e : y=0 := Subtype.ext (h.trans (congrArg (fun z:L => (z:G)) (kL x)))
    rw [e,map_zero,killed]
  · intro x y h
    have e : y=0 := Subtype.ext (h.trans (congrArg (fun z:K => (z:G)) (kK x)))
    rw [e,map_zero,killed]

#print axioms align4
#print axioms align6
#print axioms align8
#print axioms align_embeddings
#print axioms cross_elementary_model
end
end Sun34.PaperC.Transfer
