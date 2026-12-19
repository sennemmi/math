import DensePrimeOddSameDirect
import DensePrimeOddSameScale
import DensePrimeProjectionNormalization
import Mathlib.Tactic.LinearCombination

/-! Connect the three explicit scaffold outcomes to all actual lifts
of an equal coprime projected gap on an odd base. -/
namespace DensePrime.OddSameComplete

open DensePrime.BinaryCarry DensePrime.TwoHoleTransport
open DensePrime.OddSameDirect DensePrime.ProjectionNormalization

/-- The four possible normalized gap choices, in the full cyclic board. -/
theorem normalized_same {m : Nat} (hm : 0<m) (x y : Nat)
    (hx : x=m+1 ∨ x=3*m+2) (hy : y=m+1 ∨ y=3*m+2) :
    Matching (·+·) (0 : ZMod (2*(2*m+1))) (x : ZMod (2*(2*m+1))) 0 (y : ZMod (2*(2*m+1))) := by
  let H := 2*m+1
  have lo : backbone m (m+1)=3*m+1 := by
    unfold backbone
    rw [if_pos (by omega)]
    omega
  have hi : backbone m (3*m+2)=m+1 := by
    unfold backbone
    rw [if_neg (by omega)]
    omega
  have hn : ((3*m+1:Nat):ZMod (2*H))=-((m+1:Nat):ZMod (2*H)) := by
    have he : ((3*m+1:Nat):ZMod (2*H))+((m+1:Nat):ZMod (2*H))=0 := by
      rw [← Nat.cast_add,show (3*m+1)+(m+1)=2*H by dsimp [H]; omega,ZMod.natCast_self]
    linear_combination he
  have highLow : Matching (·+·) (0 : ZMod (2*H)) ((3*m+2:Nat):ZMod (2*H))
      0 ((m+1:Nat):ZMod (2*H)) := by
    have h := remove_scaffold_edge (R:=3*m+2) hm (by omega) (by omega)
    rw [hi] at h
    simpa only [Nat.cast_zero] using residue_matching (by omega) (by omega) (by omega) (by omega) h
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · apply flip_projected_column
    rw [← hn]
    have h := remove_scaffold_edge (R:=m+1) hm (by omega) (by omega)
    rw [lo] at h
    simpa only [Nat.cast_zero] using residue_matching (by omega) (by omega) (by omega) (by omega) h
  · have eq : (fun y x : ZMod (2*H) => x+y) = (fun y x => y+x) := by
      funext a b
      exact add_comm _ _
    have h := transpose highLow
    rwa [eq] at h
  · exact highLow
  · simpa only [Nat.cast_zero] using residue_matching (by omega) (by omega) (by omega) (by omega)
      (high_equal_rainbow hm)

/-- All four actual lifts of a common projected gap when that gap is a
unit modulo the odd base. This includes bases divisible by 3. -/
theorem odd_equal_unit_gap {h a R C : Nat} (hh : 3≤h) (hodd : h%2=1)
    (ha : a.Coprime h) (hR : R=a ∨ R=a+h) (hC : C=a ∨ C=a+h) :
    Matching (·+·) (0 : ZMod (2*h)) (R:ZMod (2*h)) 0 (C:ZMod (2*h)) := by
  apply OddSameScale.scale_equal_projected hodd ha hR hC
  obtain ⟨m,rfl⟩ : ∃ m : Nat, h=2*m+1 := ⟨h/2,by omega⟩
  have he : (2*m+1+1)/2=m+1 := by omega
  rw [he]
  intro x y hx hy
  exact normalized_same (m:=m) (by omega) x y
    (hx.imp_right (fun e => by omega)) (hy.imp_right (fun e => by omega))

#print axioms normalized_same
#print axioms odd_equal_unit_gap

end DensePrime.OddSameComplete
