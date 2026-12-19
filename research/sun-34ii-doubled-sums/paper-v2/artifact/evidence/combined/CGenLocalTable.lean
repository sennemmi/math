import Mathlib.Data.List.Permutation
import Mathlib.Tactic

namespace Sun34.PaperC.Tables
/-- Nondecreasing lists of length k with entries in [lo,m). -/
def hists (m : Nat) : Nat → Nat → List (List Nat)
  | 0, _ => [[]]
  | k+1, lo => (List.range m).flatMap (fun x =>
      if lo ≤ x then (hists m k x).map (x :: ·) else [])

theorem hists_complete (m lo : Nat) (d : List Nat) (hd : d.Pairwise (·≤·))
    (bounds : ∀ x ∈ d, lo≤x ∧ x<m) : d ∈ hists m d.length lo := by
  induction d generalizing lo with
  | nil => simp [hists]
  | cons x xs ih =>
    have hx := bounds x (by simp)
    simp only [List.length_cons,hists,List.mem_flatMap,List.mem_range]
    refine ⟨x,hx.2,?_⟩
    rw [if_pos hx.1]
    exact List.mem_map.mpr ⟨xs,ih x (List.pairwise_cons.mp hd).2
      (fun y hy => ⟨(List.pairwise_cons.mp hd).1 _ hy,(bounds _ (by simp [hy])).2⟩),rfl⟩

def outputs (m : Nat) (s w : List Nat) := List.zipWith (fun a b => (a+b)%m) s w

def Fits (m : Nat) (s d : List Nat) : Prop :=
  ∃ w : List Nat, w.Perm d ∧ w.length=s.length ∧ (outputs m s w).Nodup

def mixed (d : List Nat) : Bool := d.any (fun x=>x%2==0) && d.any (fun x=>x%2==1)

inductive Slot | single | oppositePair | trit | quad
deriving DecidableEq, Repr

def slotOk (m : Nat) : List Slot → List Nat → Bool
  | [], d => d.isEmpty
  | .single::r, _::d => slotOk m r d
  | .oppositePair::r, a::b::d => (a != (b+m/2)%m) && slotOk m r d
  | .trit::r, a::b::c::d =>
    (mixed [a,b,c] || ((a+b+c)%3==0)) && slotOk m r d
  | .quad::r, a::b::c::e::d =>
    (mixed [a,b,c,e] || ((a/2+b/2+c/2+e/2)%4==0)) && slotOk m r d
  | _,_ => false

/-- In C8 any mixed-parity pool works; in C6 virtual blocks denote an exact
multiset sum. none denotes a universal proper row shape. -/
def insertions (z : Nat) : List Nat → List (List Nat)
  | [] => [[z]]
  | x::xs => (z::x::xs) :: (insertions z xs).map (x::·)

def arrangements : List Nat → List (List Nat)
  | [] => [[]]
  | x::xs => (arrangements xs).flatMap (insertions x)

def needed (m : Nat) (slots : Option (List Slot)) (d : List Nat) : Bool :=
  match slots with
  | none => true
  | some r => (m==8 && mixed d) || (arrangements d).any (slotOk m r)

def digits (m : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, z => z%m :: digits m n (z/m)

def checkWitness (m : Nat) (s h : List Nat) (z : Nat) : Bool :=
  let w := digits m s.length z
  decide (w.Perm h ∧ w.length=s.length ∧ (outputs m s w).Nodup)

def checkList (m : Nat) (s : List Nat) (r : Option (List Slot)) :
    List (List Nat) → List Nat → Bool
  | [],[] => true
  | h::hs,z::zs => (!needed m r h || checkWitness m s h z) && checkList m s r hs zs
  | _,_ => false

theorem check_sound (m : Nat) (s : List Nat) (r : Option (List Slot))
    {ds : List (List Nat)} {ws : List Nat} (ok : checkList m s r ds ws = true)
    {d : List Nat} (mem : d∈ds) (need : needed m r d=true) : Fits m s d := by
  induction ds generalizing ws with
  | nil => simp at mem
  | cons h ds ih =>
    cases ws with
    | nil => simp [checkList] at ok
    | cons z zs =>
      simp only [checkList,Bool.and_eq_true] at ok
      rcases List.mem_cons.mp mem with rfl | remain
      · have hw : checkWitness m s d z=true := by simpa [need] using ok.1
        exact ⟨_,of_decide_eq_true hw⟩
      · exact ih ok.2 remain

/-- Separate the first shift so each finite kernel reduction is small. -/
theorem table (m : Nat) (s : List Nat) (r : Option (List Slot)) (k : Nat)
    (hlen : s.length=k+1)
    (cases : ∀ x : Fin m, ∀ d ∈ (hists m k x.val).map (x.val::·), needed m r d=true → Fits m s d)
    (h : List Nat) (hs : h.Pairwise (·≤·))
    (hb : ∀ i ∈ h, i<m) (hn : h.length=s.length) (need : needed m r h=true) :
    Fits m s h := by
  cases h with
  | nil => simp_all
  | cons x xs =>
    have hx := hb x (by simp)
    have e : xs.length=k := by simp_all
    apply cases ⟨x,hx⟩ _ _ need
    apply List.mem_map.mpr
    refine ⟨xs,?_,rfl⟩
    rw [←e]
    exact hists_complete m x xs (List.pairwise_cons.mp hs).2
      (fun i hi => ⟨(List.pairwise_cons.mp hs).1 _ hi,hb _ (by simp [hi])⟩)

#print axioms table
end Sun34.PaperC.Tables
