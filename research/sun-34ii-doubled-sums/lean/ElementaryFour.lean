import ElementaryPairs
import PairedGlobal
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases

namespace Sun34.Elementary
open Finset Pairs Function

/-- The actual input symbols stay arbitrary: the four index cases only say
where the first/second member of each given pair lies. No table of inputs. -/
theorem upToFour {H :Type*} [AddCommGroup H] (exp2 : ∀ z:H,z+z=0)
    {n:ℕ} (hn:n≤4) (x t:Fin n→H) (hx:Injective x)
    (hp:∀ j:Fin (n/2),t (pos j 0)=t (pos j 1)) : RowMatch x t := by
  classical
  interval_cases n
  · exact ⟨Equiv.refl _,fun {_ _} _=>Subsingleton.elim _ _⟩
  · apply constant x t hx (t 0); intro i; exact congrArg t (Subsingleton.elim _ _)
  · have h:t 0=t 1 := hp 0
    apply constant x t hx (t 0)
    intro i; fin_cases i <;> first | rfl | exact h.symm
  · have h:t 0=t 1 := hp 0
    apply two_shift x t hx (t 0) (t 2) exp2
    · intro i; fin_cases i <;> first | exact Or.inl rfl | exact Or.inl h.symm | exact Or.inr rfl
    · exact Or.inr (by decide)
  · have h:t 0=t 1 := hp 0
    have h':t 2=t 3 := hp 1
    by_cases e:t 0=t 2
    · apply constant x t hx (t 2)
      intro i; fin_cases i <;> first | rfl | exact e | exact h.symm.trans e | exact h'.symm
    · apply two_shift x t hx (t 0) (t 2) exp2
      · intro i; fin_cases i <;> first | exact Or.inl rfl | exact Or.inl h.symm | exact Or.inr rfl | exact Or.inr h'.symm
      · left
        have seteq : (univ.filter (fun i=>t i=t 2))=({2,3}:Finset (Fin 4)) := by
          ext i; fin_cases i <;> simp [←h,←h',e]
        rw [seteq]; decide

theorem globalFour {I G:Type*} [Fintype I] [AddCommGroup G] (H:AddSubgroup G) [Fintype H]
    (card : Fintype.card H≤4) (exp2 : ∀ z:H,z+z=0) (a b:I→G) (ha:Injective a) (hb:Injective b)
    (α β:G) (ca:∀ i,a i+a i-α∈H) (cb:∀ i,b i+b i-β∈H) : EitherMatch a b := by
  apply Paired.global_of_local H exp2 _ a b ha hb α β ca cb
  intro n x t hx hp
  apply upToFour exp2 _ x t hx hp
  exact (by simpa using (Fintype.card_le_of_injective x hx) : n≤Fintype.card H).trans card

#print axioms upToFour
#print axioms globalFour
end Sun34.Elementary