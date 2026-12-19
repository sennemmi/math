import CGenCrossModel

namespace Sun34.PaperC.Transfer
open Function
noncomputable section
variable {I G H Ω : Type*} [AddCommGroup G] [AddCommGroup H] [AddCommGroup Ω]

/-- Common-H matching oracle *as a premise*, in just one specified
ambient group. No oracle is introduced as an axiom. -/
def CommonInModel (I : Type*) (C : Cover H Ω) : Prop :=
  ∀ x y : I → Ω × (I → ZMod 2), Injective x → Injective y →
    (∀ i, ∃ h : H, x i+x i=(C.e h,0)) →
    (∀ i, ∃ h : H, y i+y i=(C.e h,0)) → EitherMatch x y

/-- Transfer to distinct subgroups, with compatible embeddings on their
intersection. The conclusion gives one orientation for the entire pair. -/
theorem cross_doubles (a b : I → G) (ha : Injective a) (hb : Injective b)
    (K L : AddSubgroup G) (α β : G)
    (ak : ∀ i, a i+a i-α∈K) (bl : ∀ j, b j+b j-β∈L)
    (φ : K →+ H) (ψ : L →+ H) (iφ : Injective φ) (iψ : Injective ψ)
    (compatA : ∀ x : L, ∀ y : K, (y:G)=(x:G)+(x:G) → φ y=ψ x+ψ x)
    (compatB : ∀ x : K, ∀ y : L, (y:G)=(x:G)+(x:G) → ψ y=φ x+φ x)
    (C : Cover H Ω) (common : CommonInModel I C) : EitherMatch a b := by
  let A : Side I G H := ⟨a,L,K,α,ak,ψ,iψ,φ,compatA⟩
  let B : Side I G H := ⟨b,K,L,β,bl,φ,iφ,ψ,compatB⟩
  have ab {i i' j j' : I} (h : a i+(b j+b j)=a i'+(b j'+b j')) :
      model A C i + (model B C j+model B C j) =
      model A C i' + (model B C j'+model B C j') := by
    rw [model_double,model_double]
    apply reflect_forward A C (u:=issued B j) (v:=issued B j')
    change a i+(b j+b j-β)=a i'+(b j'+b j'-β)
    simpa [add_sub_assoc] using congrArg (fun t => t-β) h
  have ba {j j' i i' : I} (h : b j+(a i+a i)=b j'+(a i'+a i')) :
      model B C j + (model A C i+model A C i) =
      model B C j' + (model A C i'+model A C i') := by
    rw [model_double,model_double]
    apply reflect_forward B C (u:=issued A i) (v:=issued A i')
    change b j+(a i+a i-α)=b j'+(a i'+a i'-α)
    simpa [add_sub_assoc] using congrArg (fun t => t-α) h
  have result := common (model A C) (model B C)
    (model_injective A C ha) (model_injective B C hb)
    (fun i => ⟨_,model_double A C i⟩) (fun i => ⟨_,model_double B C i⟩)
  rcases result with ⟨p,hp⟩ | ⟨p,hp⟩
  · left
    refine ⟨p,fun i j h => hp (ab h)⟩
  · right
    refine ⟨p,fun i j h => hp ?_⟩
    have e : b (p i)+(a i+a i)=b (p j)+(a j+a j) := by
      simpa [value,add_comm] using h
    simpa [value,add_comm] using ba e

theorem cross_subgroup (a b : I → G) (ha : Injective a) (hb : Injective b)
    (K L : AddSubgroup G) (α β : G)
    (ak : ∀ i, a i+a i-α∈K) (bl : ∀ j, b j+b j-β∈L)
    (φ : K →+ H) (ψ : L →+ H) (iφ : Injective φ) (iψ : Injective ψ)
    (compatible : ∀ x : K, ∀ y : L, (x:G)=(y:G) → φ x=ψ y)
    (C : Cover H Ω) (common : CommonInModel I C) : EitherMatch a b := by
  apply cross_doubles a b ha hb K L α β ak bl φ ψ iφ iψ _ _ C common
  · intro k l h; simpa using compatible l (k+k) h
  · intro k l h; simpa using (compatible (k+k) l h.symm).symm

#print axioms cross_doubles
#print axioms cross_subgroup
end
end Sun34.PaperC.Transfer
