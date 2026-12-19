import BinaryArithmetic

namespace Sun34.Binary
open Finset
universe u
variable {G : Type u} [AddCommGroup G] [DecidableEq G] {I : Type*} [Fintype I]

noncomputable def rows (a : I → G) : Finset G := by classical exact univ.image a
noncomputable def fibre (A : Finset G) (x : G) := A.filter fun y => y+y=x

lemma mem_rows (a : I → G) (i : I) : a i∈rows a := by classical exact mem_image.mpr ⟨i,mem_univ _,rfl⟩

lemma pull_card (a : I → G) (ha : Function.Injective a) (P : Finset G) (hs : P⊆rows a) :
    (univ.filter fun i => a i∈P).card = P.card := by
  classical
  let S := univ.filter fun i => a i∈P
  have e : S.image a = P := by
    ext x
    constructor
    · intro hx; obtain ⟨i,hi,rfl⟩ := mem_image.mp hx; exact (mem_filter.mp hi).2
    · intro hx; obtain ⟨i,-,rfl⟩ := mem_image.mp (hs hx); exact mem_image.mpr ⟨i,by simpa [S] using hx,rfl⟩
  exact (card_image_of_injective S ha).symm.trans (congrArg Finset.card e)

lemma allowed_match (a b : I → G) (ha : Function.Injective a) (hb : Function.Injective b)
    (β t : G) (lab : ∀ x ∈ rows b, x+x=β ∨ x+x=β+t)
    (ok : Allowed (rows a) t (fibre (rows b) (β+t)).card) : Matches a b false := by
  classical
  obtain ⟨P,hs,hc,hclose⟩ := ok
  let S := univ.filter fun i => a i∈P
  apply ofClosed a b ha β t (fun i => lab _ (mem_rows _ i)) S
  · intro i hi j hj
    exact mem_filter.mpr ⟨mem_univ _,hj ▸ hclose _ ((mem_filter.mp hi).2) (hj ▸ mem_rows a j)⟩
  · have hcard := pull_card b hb (fibre (rows b) (β+t)) (filter_subset _ _)
    have e : (univ.filter fun i => b i ∈ fibre (rows b) (β+t)) =
        (univ.filter fun i => b i+b i=β+t) := by ext i; simp [fibre,mem_rows]
    rw [e] at hcard
    exact (pull_card _ ha _ hs).trans (hc.trans hcard.symm)

lemma reverse_match (a b : I → G) (h : Matches b a false) : Matches a b true := by
  obtain ⟨σ,h⟩ := h
  refine ⟨σ.symm,fun {i j} e => σ.symm.injective (h ?_)⟩
  simpa [value,add_comm,add_left_comm,add_assoc] using e

lemma constant_match (a b : I → G) (ha : Function.Injective a) (β : G) (h : ∀ i, b i+b i=β) :
    Matches a b false := by
  refine ⟨Equiv.refl _,fun {i j} e => ha (add_right_cancel (b:=β) ?_)⟩
  simpa [value,h] using e

lemma two_labels (S : Finset G) (h : S.card≤2) :
    ∃ α s : G, ∀ y∈S, y=α ∨ y=α+s := by
  classical
  by_cases e0 : S.card=0
  · exact ⟨0,0,by simp [card_eq_zero.mp e0]⟩
  by_cases e1 : S.card=1
  · obtain ⟨x,rfl⟩ := card_eq_one.mp e1
    exact ⟨x,0,by simp⟩
  obtain ⟨x,y,-,rfl⟩ := card_eq_two.mp (by omega : S.card=2)
  exact ⟨x,y-x,by intro z hz; simpa [add_comm,add_left_comm,add_assoc] using hz⟩

private lemma no_mixed {A B : Finset G} {α β s t : G} (size : A.card=B.card)
    (s2 : addOrderOf s=2) (t4 : addOrderOf t=4) (eq : s=t+t)
    (bad : ¬Allowed A t (fibre B (β+t)).card) (rev : ¬Allowed B s (fibre A (α+s)).card) :
    False := by
  have kA : (fibre A (α+s)).card ≤ B.card := size ▸ (card_le_card (filter_subset _ _) : (fibre A (α+s)).card≤A.card)
  have kB : (fibre B (β+t)).card ≤ A.card := size.symm ▸ (card_le_card (filter_subset _ _) : (fibre B (β+t)).card≤B.card)
  obtain ⟨bs,oddA⟩ := reject_two s2 kA rev
  have evenB := even_stable s2 bs
  have evenKB := even_fibre s2 bs (β+t)
  have ast := reject_four_even t4 kB (size.symm ▸ evenB) evenKB bad
  have ast' : Stable A s := by intro x hx; simpa [eq,add_assoc] using ast _ (ast _ hx)
  have evenA := even_fibre s2 ast' (α+s)
  change (fibre A (α+s)).card % 2=0 at evenA
  omega

/-- Full all-n alternative for both sets having at most two doubled labels. -/
theorem binary (a b : I → G) (ha : Function.Injective a) (hb : Function.Injective b)
    (ca : ((rows a).image fun x => x+x).card≤2) (cb : ((rows b).image fun x => x+x).card≤2) :
    EitherMatch a b := by
  classical
  obtain ⟨α,s,la⟩ := two_labels _ ca
  obtain ⟨β,t,lb⟩ := two_labels _ cb
  have labA : ∀ x∈rows a, x+x=α ∨ x+x=α+s := fun x hx => la _ (mem_image.mpr ⟨x,hx,rfl⟩)
  have labB : ∀ x∈rows b, x+x=β ∨ x+x=β+t := fun x hx => lb _ (mem_image.mpr ⟨x,hx,rfl⟩)
  by_cases hf : Matches a b false
  · exact Or.inl hf
  by_cases hr : Matches b a false
  · exact Or.inr (reverse_match _ _ hr)
  exfalso
  have ts : t≠0 := by
    intro e; apply hf
    exact constant_match a b ha β (fun i => by simpa [e] using labB (b i) (mem_rows b i))
  have ss : s≠0 := by
    intro e; apply hr
    exact constant_match b a hb α (fun i => by simpa [e] using labA (a i) (mem_rows a i))
  have bad : ¬Allowed (rows a) t (fibre (rows b) (β+t)).card := fun h => hf (allowed_match _ _ ha hb _ _ labB h)
  have rev : ¬Allowed (rows b) s (fibre (rows a) (α+s)).card := fun h => hr (allowed_match _ _ hb ha _ _ labA h)
  have size : (rows a).card = (rows b).card := by simp [rows,card_image_of_injective _ ha,card_image_of_injective _ hb]
  have kA : (fibre (rows a) (α+s)).card ≤ (rows b).card := size ▸ (card_le_card (filter_subset _ _) : (fibre (rows a) (α+s)).card≤(rows a).card)
  have kB : (fibre (rows b) (β+t)).card ≤ (rows a).card := size.symm ▸ (card_le_card (filter_subset _ _) : (fibre (rows b) (β+t)).card≤(rows b).card)
  have oa : Orbit (rows a) t := not_not.mp (fun h => bad (acyclic_allowed h kB))
  have ob : Orbit (rows b) s := not_not.mp (fun h => rev (acyclic_allowed h kA))
  rcases classify_orbit ts oa labA with t2 | ⟨t4,eq,s2⟩
  · rcases classify_orbit ss ob labB with s2 | ⟨s4,eq,t2⟩
    · obtain ⟨ast,-⟩ := reject_two t2 kB bad
      obtain ⟨bst,oddA⟩ := reject_two s2 kA rev
      have evenA := even_fibre t2 ast (α+s)
      change (fibre (rows a) (α+s)).card % 2=0 at evenA
      omega
    · exact no_mixed size.symm t2 s4 eq rev bad
  · exact no_mixed size s2 t4 eq bad rev

#print axioms binary
end Sun34.Binary