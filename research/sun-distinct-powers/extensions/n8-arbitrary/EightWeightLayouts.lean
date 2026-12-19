import Mathlib

namespace SunDistinctPowers.EightLocal

/-- Positive compositions; order inside a class is part of the
certificate, while the order of classes can be arbitrary. -/
def compositionFuel : ℕ → ℕ → List (List ℕ)
  | 0, 0 => [[]]
  | 0, _+1 => []
  | _+1, 0 => [[]]
  | fuel+1, n+1 => (List.range (n+1)).flatMap fun j =>
      (compositionFuel fuel (n-j)).map (fun tail => (j+1)::tail)

def widthCompositions (n : ℕ) := compositionFuel n n

private theorem mem_compositionFuel_of_pos (a : List ℕ)
    (ha : ∀ i ∈ a, 0 < i) (f : ℕ) (hf : a.sum ≤ f) :
    a ∈ compositionFuel f a.sum := by
  induction a generalizing f with
  | nil => cases f <;> simp [compositionFuel]
  | cons i a ih =>
    have hi := ha i (by simp)
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
    have hh : ((j+1)::a).sum = (j+a.sum)+1 := by simp; omega
    cases f with
    | zero => rw [hh] at hf; omega
    | succ fuel =>
      have ht := ih (fun k h => ha k (by simp [h])) fuel (by rw [hh] at hf; omega)
      rw [hh,compositionFuel]
      apply List.mem_flatMap.mpr
      refine ⟨j,List.mem_range.mpr (by omega),?_⟩
      apply List.mem_map.mpr
      refine ⟨a,?_,rfl⟩
      simpa using ht

theorem mem_compositions_of_pos (a : List ℕ) (ha : ∀ i ∈ a, 0 < i) :
    a ∈ widthCompositions a.sum :=
  mem_compositionFuel_of_pos a ha _ le_rfl
/-- An approved concrete table of weight rows. Pair weights may
be nonconsecutive, with squared difference free of prime factors >7. -/
def permittedWeights : ℕ → List (List ℕ)
  | 1 => (List.range 8).map (fun i => [i+1])
  | 2 => (List.range 8).flatMap fun i => (List.range 8).filterMap fun j =>
      if i<j then
        if ((j+1)*(j+1)-(i+1)*(i+1)) % 11 ≠ 0 ∧ ((j+1)*(j+1)-(i+1)*(i+1)) % 13 ≠ 0
        then some [i+1,j+1] else none
      else none
  | 3 => [[1,2,3],[4,5,6],[5,6,7],[6,7,8]]
  | 4 => [[1,2,3,4],[5,6,7,8]]
  | 5 => [[1,2,3,4,5]]
  | 6 => [[1,2,3,4,5,6]]
  | 7 => [[1,2,3,4,5,6,7]]
  | 8 => [[1,2,3,4,5,6,7,8]]
  | _ => []

def allocateEight : List ℕ → List ℕ → Option (List (List ℕ))
  | [], available => if available.isEmpty then some [] else none
  | n::ns, available => (permittedWeights n).findSome? fun b =>
      if b.all (fun i => available.contains i) then
        (allocateEight ns (available.filter (fun i => !b.contains i))).map (b::·)
      else none

-- Test the actual supported partition space, not a prefix convention.
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem all_eight_compositions_allocated :
    (widthCompositions 8).all
      (fun ns => (allocateEight ns [1,2,3,4,5,6,7,8]).isSome) = true := by decide

theorem allocation_exists (ns : List ℕ) (hpos : ∀ i ∈ ns, 0 < i)
    (hsum : ns.sum = 8) :
    ∃ blocks, allocateEight ns [1,2,3,4,5,6,7,8] = some blocks := by
  have hm := mem_compositions_of_pos ns hpos
  rw [hsum] at hm
  have h := List.all_eq_true.mp all_eight_compositions_allocated ns hm
  cases hb : allocateEight ns [1,2,3,4,5,6,7,8] with
  | none => simp [hb] at h
  | some b => exact ⟨b,rfl⟩

#print axioms all_eight_compositions_allocated
#print axioms allocation_exists
end SunDistinctPowers.EightLocal
