import CGenRank
namespace Sun34.PaperC.Support
noncomputable section
open scoped Classical
variable {G : Type*} [AddCommGroup G]
def pool (A : Finset G) : Finset G := A.image (fun x => x+x)

structure Reps (A : Finset G) where
  pick : A → G
  mem : ∀ x, pick x ∈ A
  doubles : ∀ x, pick x + pick x = (x:G) + x
  constant : ∀ {x y : A}, (x:G)+x=(y:G)+y → pick x=pick y
  anchor : G
  gen : List G
  bound : gen.length=(pool A).card-1
  covered : ∀ x, pick x - anchor = 0 ∨ pick x-anchor∈gen

def reps (A : Finset G) (hA : A.Nonempty) : Reps A := by
  let P := pool A
  let c : A → P := fun x => ⟨x.val+x.val,Finset.mem_image_of_mem _ x.property⟩
  let get (t:P) := (Finset.mem_image.mp t.property).choose
  have hg (t:P) : get t∈A ∧ get t+get t=t.val := (Finset.mem_image.mp t.property).choose_spec
  let x₀ : A := ⟨hA.choose,hA.choose_spec⟩
  let t₀ := c x₀
  let T : Finset P := Finset.univ.erase t₀
  let gen := T.toList.map (fun t => get t-get t₀)
  refine ⟨fun x => get (c x),fun x => (hg (c x)).1,fun x => (hg (c x)).2,
    fun {x y} h => congrArg get (Subtype.ext h),get t₀, gen,?_,?_⟩
  · simp [gen,T,P]
  · intro x
    by_cases h : c x = t₀
    · exact Or.inl (by rw [h,sub_self])
    · right
      exact List.mem_map.mpr ⟨c x, by simpa [T] using h,rfl⟩

theorem reps_two (A : Finset G) (R : Reps A) (x:A) :
    ((x:G)-R.pick x)+((x:G)-R.pick x)=0 := by
  calc _ = ((x:G)+x)-(R.pick x+R.pick x) := by abel
       _ = 0 := by rw [R.doubles,sub_self]

def offset (A : Finset G) (R : Reps A) (x:A) := (x:G)-R.pick x

theorem finiteSetCore (A B : Finset G) (hneA : A.Nonempty) (hneB : B.Nonempty) :
    ∃ (U : Reps A) (V : Reps B) (S : AddSubgroup G),
      Finite (core S) ∧ Nat.card (core S) ≤ 2^((pool A).card+(pool B).card-2) ∧
      (∀ (i i' : A) (j j' : B), (i:G)+(j+j)=(i':G)+(j'+j') →
          offset A U i' - offset A U i ∈ core S) ∧
      (∀ (j j' : B) (i i' : A), (j:G)+(i+i)=(j':G)+(i'+i') →
          offset B V j' - offset B V j ∈ core S) := by
  let U := reps A hneA
  let V := reps B hneB
  let xs := U.gen++V.gen
  let S := generated xs
  have ma (i:A) : U.pick i-U.anchor ∈ S := by
    rcases U.covered i with h | h
    · rw [h]; exact S.zero_mem
    · exact mem_generated (List.mem_append_left _ h)
  have mb (j:B) : V.pick j-V.anchor ∈ S := by
    rcases V.covered j with h | h
    · rw [h]; exact S.zero_mem
    · exact mem_generated (List.mem_append_right _ h)
  have a_pos : 0 < (pool A).card := Finset.card_pos.mpr (hneA.image _)
  have b_pos : 0 < (pool B).card := Finset.card_pos.mpr (hneB.image _)
  have size : xs.length = (pool A).card+(pool B).card-2 := by
    simp only [xs,List.length_append,U.bound,V.bound]; omega
  have go (C D : Finset G) (R : Reps C) (T : Reps D)
      (mR : ∀ i, R.pick i-R.anchor∈S) (mT : ∀ j, T.pick j-T.anchor∈S)
      (i i' : C) (j j' : D)
      (hit : (i:G)+((j:G)+j)=(i':G)+((j':G)+j')) :
      offset C R i' - offset C R i ∈ core S := by
    apply collision_mem_core S (mR i) (mR i') (mT j) (mT j') (reps_two C R i)
      (reps_two C R i') (reps_two D T j) (reps_two D T j')
    calc _ = ((i:G)+((j:G)+j)) - (R.anchor+(T.anchor+T.anchor)) := by abel
         _ = _ := by rw [hit]; abel
  refine ⟨U,V,S,(bounded_core xs).1,?_,go A B U V ma mb,go B A V U mb ma⟩
  simpa [size] using (bounded_core xs).2

#print axioms reps_two
#print axioms finiteSetCore
end
end Sun34.PaperC.Support
