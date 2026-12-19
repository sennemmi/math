import PairedGlobal

/-! Remove the same number of full cosets on both sides by reflection.
Partial cosets require a separate (and substantially smaller) local lemma.
The ambient group need not be finite. -/
namespace Sun34.Full
open Pairs Paired Finset
noncomputable section
open scoped Classical
variable {I G : Type*} [Fintype I] [AddCommGroup G]
variable (H : AddSubgroup G) [Fintype H] (a : I→G)

abbrev Tags := ↥(tags H a)
abbrev Block (j : Tags H a) := Fib (tag H a) j

def origin (j : Tags H a) : Block H a j :=
  Classical.choice (show Nonempty (Block H a j) from by
    obtain ⟨i,_,hi⟩ := mem_image.mp j.property
    exact ⟨⟨i,Subtype.ext hi⟩⟩)

def coord (j : Tags H a) (x : Block H a j) : H :=
  ⟨a x-a (origin H a j),QuotientAddGroup.eq_iff_sub_mem.mp
    (congrArg Subtype.val (x.property.trans (origin H a j).property.symm) :
      QuotientAddGroup.mk' H (a x)=QuotientAddGroup.mk' H (a (origin H a j)))⟩

theorem coord_injective (ha : Function.Injective a) (j : Tags H a) : Function.Injective (coord H a j) := by
  intro x y h
  exact Subtype.ext (ha (sub_left_inj.mp (congrArg Subtype.val h)))

def FullIx := {j : Tags H a // Fintype.card (Block H a j)=Fintype.card H}
noncomputable instance fullFintype : Fintype (FullIx H a) := by unfold FullIx; infer_instance

def fullEquiv (ha : Function.Injective a) (j : FullIx H a) : Block H a j.val ≃ H :=
  Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card _).mpr ⟨coord_injective H a ha _,j.property⟩)

def fullSlot (ha : Function.Injective a) : FullIx H a × H ↪ I where
  toFun z := ((fullEquiv H a ha z.1).symm z.2).val
  inj' := by
    rintro ⟨i,x⟩ ⟨j,y⟩ eq
    have e : i=j := Subtype.ext ((((fullEquiv H a ha i).symm x).property).symm.trans
      ((congrArg (tag H a) eq).trans ((fullEquiv H a ha j).symm y).property))
    subst j
    exact Prod.ext rfl ((fullEquiv H a ha i).symm.injective (Subtype.ext eq))

/-- External Alon is needed only for this non-full local statement; the
following global glue does not assume any other transversal principle. -/
def Partial (H : Type*) [Fintype H] [AddCommGroup H] : Prop :=
  ∀ (n : ℕ), n<Fintype.card H → ∀ x t : Fin n→H, Function.Injective x →
    ∃ σ : Equiv.Perm (Fin n), Function.Injective fun i => x i+t (σ i)

theorem coord_val (j : Tags H a) (x : Block H a j) :
    (coord H a j x:G)=a x-a (origin H a j) := rfl

theorem full_refl (b : I→G) (ha : Function.Injective a) (hb : Function.Injective b)
    (h : Fintype.card (FullIx H a)≤Fintype.card (FullIx H b)) :
    ∃ π : Equiv.Perm I, ∀ j : FullIx H a, ∃ k : FullIx H b, ∀ v:H,
      π (fullSlot H a ha (j,v))=fullSlot H b hb (k,-v) := by
  obtain ⟨emb⟩ := Function.Embedding.nonempty_of_card_le h
  let ij : FullIx H a × H ↪ FullIx H b × H := emb.prodMap ((Equiv.neg H).toEmbedding)
  obtain ⟨π,hπ⟩ := extend_embeddings (fullSlot H a ha) (ij.trans (fullSlot H b hb))
  exact ⟨π,fun j=>⟨emb j,fun v=>hπ (j,v)⟩⟩

#print axioms full_refl
end
end Sun34.Full