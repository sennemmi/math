import CGenCrossAlign
import CubeStructural
import C4Engine

namespace Sun34.PaperC.Transfer
open Function
noncomputable section
variable {G I H Ω : Type*} [AddCommGroup G] [AddCommGroup H] [AddCommGroup Ω]

def tagged (I : Type*) (C : Cover H Ω) : H →+ Ω × (I → ZMod 2) := C.e.prod 0
theorem tagged_inj (I : Type*) (C : Cover H Ω) : Injective (tagged I C) :=
  fun x y h => C.inj (congrArg Prod.fst h)

/-- In the exact synthetic ambient, use the previously kernel-checked C4 theorem. -/
theorem common4 (I : Type*) [Fintype I] : CommonInModel I (cyclicCover 4) := by
  let f := tagged I (cyclicCover 4)
  let e : ZMod 4 ≃+ f.range := AddMonoidHom.ofInjective (tagged_inj I (cyclicCover 4))
  letI : Fintype f.range := Fintype.ofEquiv (ZMod 4) e.toEquiv
  intro a b ha hb hA hB
  apply C4Blocks.global f.range e.symm a b ha hb 0 0
  · intro i; obtain ⟨h,eq⟩ := hA i; rw [sub_zero,eq]; exact ⟨h,rfl⟩
  · intro i; obtain ⟨h,eq⟩ := hB i; rw [sub_zero,eq]; exact ⟨h,rfl⟩

theorem commonCube (I : Type*) [Fintype I] :
    CommonInModel I (productCover (Fin 3) (cyclicCover 2)) := by
  let C := productCover (Fin 3) (cyclicCover 2)
  let f := tagged I C
  let e : Geometry.E ≃+ f.range := AddMonoidHom.ofInjective (tagged_inj I C)
  intro a b ha hb hA hB
  apply Elementary.rankThree f.range e.symm.toAddMonoidHom e.symm.injective a b ha hb 0 0
  · intro i; obtain ⟨h,eq⟩ := hA i; rw [sub_zero,eq]; exact ⟨h,rfl⟩
  · intro i; obtain ⟨h,eq⟩ := hB i; rw [sub_zero,eq]; exact ⟨h,rfl⟩

/-- Unconditional, unbounded n, distinct elementary subgroups each of rank ≤3.
The embeddings need not agree on their intersection; their joint span need not
have rank at most three. -/
theorem cross_rank_three [Fintype I] (a b : I → G) (ha : Injective a) (hb : Injective b)
    (K L : AddSubgroup G) (α β : G)
    (ak : ∀ i, a i+a i-α∈K) (bl : ∀ j, b j+b j-β∈L)
    (φ : K →+ Geometry.E) (ψ : L →+ Geometry.E) (iφ : Injective φ) (iψ : Injective ψ) :
    EitherMatch a b := cross_elementary_model a b ha hb K L α β ak bl φ ψ iφ iψ (commonCube I)

theorem cross_cyclic_model [Fintype I] (m : Nat) [NeZero m] (ok : Align m)
    (a b : I → G) (ha : Injective a) (hb : Injective b) (K L : AddSubgroup G) (α β : G)
    (ak : ∀ i, a i+a i-α∈K) (bl : ∀ j, b j+b j-β∈L)
    (φ : K →+ ZMod m) (ψ : L →+ ZMod m) (iφ : Injective φ) (iψ : Injective ψ)
    (common : CommonInModel I (cyclicCover m)) : EitherMatch a b := by
  letI : IsAddCyclic K := isAddCyclic_of_injective φ iφ
  letI : IsAddCyclic (K ⊓ L : AddSubgroup G) := AddSubgroup.isAddCyclic_of_le (show K⊓L≤K from inf_le_left)
  obtain ⟨ψ',inj,agree⟩ := align_embeddings m ok K L φ ψ iφ iψ
  exact cross_subgroup _ _ ha hb K L α β ak bl φ ψ' iφ inj agree _ common

/-- Unconditional all-cardinality result for two distinct cyclic subgroups
embedding into C4. The compatible parametrizations are constructed, not assumed. -/
theorem cross_four [Fintype I] (a b : I → G) (ha : Injective a) (hb : Injective b)
    (K L : AddSubgroup G) (α β : G)
    (ak : ∀ i, a i+a i-α∈K) (bl : ∀ j, b j+b j-β∈L)
    (φ : K →+ ZMod 4) (ψ : L →+ ZMod 4) (iφ : Injective φ) (iψ : Injective ψ) :
    EitherMatch a b := cross_cyclic_model 4 align4 a b ha hb K L α β ak bl φ ψ iφ iψ (common4 I)

#print axioms common4
#print axioms commonCube
#print axioms cross_rank_three
#print axioms cross_cyclic_model
#print axioms cross_four
end
end Sun34.PaperC.Transfer
