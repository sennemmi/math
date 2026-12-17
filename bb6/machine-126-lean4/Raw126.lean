import Audit400
import EntryChunks

/-!
The 126 result starts from its own machine string.  Strings use the
standard two triples per state, separated by one underscore.  The
Halt transition writes 1 and goes right into state 6.  State 6 is
absorbing.  The semantic connection permutes A→B, B→C, C→D, D→E,
E→F, F→A, halting→halting.  It does not transfer an initial state.
-/
namespace Fellow.Spec

structure Config where
  state : Nat
  head : Int
  tape : Int → Bool

def start : Config := ⟨0,0,fun _ => false⟩

def transition (machine : String) (s : Nat) (b : Bool)
    (h : Int) (w : Int → Bool) : Config :=
  if s < 6 then
    match machine.toList.drop (7*s + (if b then 3 else 0)) with
    | x :: d :: q :: _ =>
      if x = '-' then ⟨6,h+1,fun y => if y=h then true else w y⟩
      else ⟨q.toNat - 'A'.toNat, if d='L' then h-1 else h+1,
        fun y => if y=h then decide (x='1') else w y⟩
    | _ => ⟨6,h,w⟩
  else ⟨s,h,w⟩

def step (m : String) (x : Config) : Config :=
  transition m x.state (x.tape x.head) x.head x.tape

def run (m : String) : Nat → Config → Config
  | 0, c => c
  | k+1, c => run m k (step m c)

def after (m : String) (n : Nat) := run m n start

open D400.State
def stateMap : Nat → D400.State
  | 0 => B | 1 => C | 2 => D | 3 => E | 4 => F | 5 => A | _ => H

def rename (c : Config) : Audit400.Raw := ⟨stateMap c.state, c.head, c.tape⟩
def machine := "1RB0RF_1LC1LF_1RD1LC_---1RE_0RC1RF_1RA0LB"

set_option maxRecDepth 2048 in
theorem bitLaw (s : Nat) (b : Bool) (h : Int) (w : Int → Bool) :
    rename (transition machine s b h w) =
     match stateMap s with
     | H => ⟨H,h,w⟩
     | q => Audit400.perform w h (Audit400.table q b) := by
  match s with
  | 0 | 1 | 2 | 3 | 4 | 5 => cases b <;> rfl
  | s+6 =>
    have hs : ¬s+6 < 6 := by omega
    rw [transition,if_neg hs]
    rfl

theorem oneStep (c : Config) :
    rename (step machine c) = Audit400.next (rename c) := by
  rw [step, bitLaw]
  simp only [Audit400.next, rename]
  cases stateMap c.state <;> rfl

theorem allSteps (n : Nat) (c : Config) :
    rename (run machine n c) = Audit400.execute n (rename c) := by
  induction n generalizing c with
  | zero => rfl
  | succ k ih => rw [run,ih,oneStep,Audit400.execute]

theorem startingView :
    Audit400.view .right (rename start) = Fellow.fromB := by
  change D400.Cfg.R B D400.blank (D400.o D400.blank) = _
  rw [D400.oblank]
  rfl

theorem bb6_126 (n : Nat) :
    (after "1RB0RF_1LC1LF_1RD1LC_---1RE_0RC1RF_1RA0LB" n).state < 6 := by
  change (run machine n start).state < 6
  apply Classical.byContradiction
  intro bad
  have h : stateMap (run machine n start).state = H := by
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt bad)
    rw [hk, Nat.add_comm]
    rfl
  obtain ⟨d,hd⟩ := Audit400.simulate n .right (rename start)
  rw [startingView, ←allSteps] at hd
  apply Fellow.safeB n
  rw [hd]
  cases d <;> simp [Audit400.view,rename,h,D400.halted]

#print axioms bitLaw
#print axioms bb6_126
end Fellow.Spec
