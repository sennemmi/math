import DensePrimeF2TwoHole
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Pi

/-! Necessity and sufficiency of the two-hole sum condition in elementary
2-groups of dimension at least two. -/
namespace DensePrime.F2TwoHoleExact

open DensePrime.F2SmallHoles
open scoped BigOperators

private theorem double_zero (a : ZMod 2) : a+a=0 := by
  have h : (2:ZMod 2) = 0 := by decide
  rw [← two_mul,h,zero_mul]

private theorem vec_double_zero {d : Nat} (x : Vec d) : x+x=0 := by
  funext i
  exact double_zero _

private theorem neg_eq_self {d : Nat} (x : Vec d) : -x=x := by
  apply add_left_cancel (a:=x)
  rw [add_neg_cancel,vec_double_zero]

private theorem zmod_flip {x : ZMod 2} : x ≠ 0 → x+1=0 :=
  (by decide : ∀ x : ZMod 2, x≠0 → x+1=0) x

private theorem eval_sum {d : Nat} (s : Finset (Vec d)) (i : Fin (d+2)) :
    (∑ x ∈ s, x) i = ∑ x ∈ s, x i := by
  exact Finset.sum_apply i s (fun x : Vec d => x)

/-- The sum of every vector in dimension d+2 is zero. Pair by translating an
independent coordinate, so each summand in each coordinate occurs twice. -/
theorem sum_all_vectors (d : Nat) : (∑ x : Vec d, x) = 0 := by
  classical
  funext i
  change (∑ x : Vec d, x) i = 0
  rw [eval_sum]
  let j : Fin (d+2) := if i.val=0 then ⟨1,by omega⟩ else ⟨0,by omega⟩
  have hij : i≠j := by
    intro e
    have h := congrArg Fin.val e
    by_cases h0 : i.val=0 <;> simp [j,h0] at h
  let v : Vec d := fun k => if k=j then 1 else 0
  let p : Vec d → Prop := fun x => x j=0
  have hvj : v j=1 := by simp [v]
  have hvi : v i=0 := by simp [v,hij]
  have he :
      (∑ x ∈ (Finset.univ.filter p), x i) =
      ∑ x ∈ (Finset.univ.filter (fun x => ¬ p x)), x i := by
    refine Finset.sum_bij (fun x _ => x+v) ?_ ?_ ?_ ?_
    · intro x hx
      have h : x j=0 := (Finset.mem_filter.mp hx).2
      simp [p,Pi.add_apply,h,hvj]
    · intro x _ y _ h
      exact add_right_cancel h
    · intro y hy
      have h : y j≠0 := (Finset.mem_filter.mp hy).2
      refine ⟨y+v,?_,?_⟩
      · simp [p,Pi.add_apply,hvj,zmod_flip h]
      · rw [add_assoc,vec_double_zero,add_zero]
    · intro x _
      simp [Pi.add_apply,hvi]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ p (fun x => x i), ← he, double_zero]

private theorem sum_after_two {d : Nat} (a b : Vec d) (hab : a ≠ b) :
    (∑ x : {x : Vec d // x≠a ∧ x≠b}, x.val) = -(a+b) := by
  classical
  let D : Finset (Vec d) := {a,b}
  have hD (x : Vec d) : x ∈ Finset.univ \ D ↔ x ≠ a ∧ x ≠ b := by
    simp [D,not_or]
  have h := Finset.sum_sdiff (f:=id) (Finset.subset_univ D)
  change (∑ x ∈ Finset.univ \ D, x) + (∑ x ∈ D, x) = ∑ x : Vec d, x at h
  have hsub : (∑ x ∈ Finset.univ \ D, x) =
      ∑ x : {x : Vec d // x≠a ∧ x≠b}, x.val :=
    Finset.sum_subtype _ hD (fun x : Vec d => x)
  rw [hsub,sum_all_vectors] at h
  change (∑ x : {x : Vec d // x≠a ∧ x≠b}, x.val) + (∑ x ∈ D, x) = 0 at h
  have hpair : (∑ x ∈ D, x) = a+b := by simp [D,hab]
  rw [hpair] at h
  exact eq_neg_of_add_eq_zero_left h

theorem twoHole_iff {d : Nat} (a₀ a₁ b₀ b₁ : Vec d) (ha : a₁ ≠ a₀) (hb : b₁ ≠ b₀) :
    (∃ f : {x : Vec d // x ≠ a₀ ∧ x ≠ a₁} → {x : Vec d // x ≠ b₀ ∧ x ≠ b₁},
      Function.Bijective f ∧ Function.Injective (fun x => x.val + (f x).val)) ↔
    a₁-a₀ ≠ b₁-b₀ := by
  classical
  constructor
  · rintro ⟨f,hf,hcolour⟩ hs
    let R := {x : Vec d // x ≠ a₀ ∧ x ≠ a₁}
    let C := {x : Vec d // x ≠ b₀ ∧ x ≠ b₁}
    let col : R → Vec d := fun x => x.val+(f x).val
    have hp : a₀+a₁=b₀+b₁ := by
      simpa only [sub_eq_add_neg,neg_eq_self,add_comm] using hs
    have hcolourSum : (∑ x : R, col x)=0 := by
      change (∑ x : R, (x.val+(f x).val))=0
      rw [Finset.sum_add_distrib]
      have hcf := Equiv.sum_comp (Equiv.ofBijective f hf) (fun x : C => x.val)
      change (∑ x : R, (f x).val)=(∑ x : C, x.val) at hcf
      rw [hcf, sum_after_two a₀ a₁ ha.symm, sum_after_two b₀ b₁ hb.symm, hp, vec_double_zero]
    let S : Finset (Vec d) := Finset.univ.image col
    have hS : ∑ x ∈ S, x = 0 := by
      unfold S
      rw [Finset.sum_image (fun x _ y _ e => hcolour e)]
      exact hcolourSum
    have hcard : (Finset.univ \ S).card = 2 := by
      have hR : Fintype.card R = Fintype.card (Vec d)-2 := by
        let P : Finset (Vec d) := {a₀,a₁}
        have hcP : P.card=2 := Finset.card_eq_two.mpr ⟨a₀,a₁,ha.symm,rfl⟩
        have hs := Fintype.card_of_subtype (Finset.univ \ P)
          (fun x : Vec d => by simp [P,not_or] :
            ∀ x : Vec d, x ∈ Finset.univ \ P ↔ x ≠ a₀ ∧ x ≠ a₁)
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ P),Finset.card_univ,hcP] at hs
        exact hs
      have hcS : S.card = Fintype.card R := by
        change (Finset.univ.image col).card = Fintype.card R
        have hinj : Function.Injective col := hcolour
        rw [Finset.card_image_of_injective _ hinj,Finset.card_univ]
      have hsub := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
      rw [hcS,hR,Finset.card_univ] at hsub
      have hn : 2≤Fintype.card (Vec d) := by
        have hp : ({a₀,a₁} : Finset (Vec d)).card = 2 :=
          Finset.card_eq_two.mpr ⟨a₀,a₁,ha.symm,rfl⟩
        simpa only [hp,Finset.card_univ] using
          Finset.card_le_card (Finset.subset_univ ({a₀,a₁} : Finset (Vec d)))
      omega
    obtain ⟨u,v,huv,huv'⟩ := Finset.card_eq_two.mp hcard
    have hsum := Finset.sum_sdiff (f:=id) (Finset.subset_univ S)
    change (∑ x ∈ Finset.univ \ S, x) + (∑ x ∈ S, x) = ∑ x : Vec d, x at hsum
    rw [huv',hS,sum_all_vectors,add_zero] at hsum
    have hsum' : u+v=0 := by simpa [huv] using hsum
    exact huv (by simpa only [neg_eq_self] using eq_neg_of_add_eq_zero_left hsum')
  · intro h
    exact DensePrime.F2TwoHole.twoHole a₀ a₁ b₀ b₁ ha hb h

#print axioms sum_all_vectors
#print axioms twoHole_iff

end DensePrime.F2TwoHoleExact

