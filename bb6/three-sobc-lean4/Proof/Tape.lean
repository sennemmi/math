import Machine
/- A second, literal interpretation of standard BBChallenge strings.
   Unlike the proof's finite zipper, this uses integer head coordinates,
   a function Int → Bool for the entire tape, and state numbers A=0,...,F=5.
   Position 0 starts under the head. Missing transitions stop (state 6).
   No proof-specific words or normalization participate in this semantics. -/
namespace BB.Spec

structure World where
  state : Nat
  pos : Int
  cells : Int → Bool

def blank : World := ⟨0, 0, fun _ => false⟩

structure Command where
  mark : Bool
  right : Bool
  target : Nat

def letter : Char → Nat
  | 'A' => 0 | 'B' => 1 | 'C' => 2 | 'D' => 3 | 'E' => 4 | 'F' => 5 | _ => 6

def parse (text : String) (state : Nat) (symbol : Bool) : Command :=
  if state < 6 then
    match text.toList.drop (state * 7 + (if symbol then 3 else 0)) with
    | '-'::'-'::'-'::_ => ⟨true,true,6⟩
    | w::d::q::_ => ⟨w == '1', d == 'R', letter q⟩
    | _ => ⟨true,true,6⟩
  else ⟨symbol,true,6⟩

def applyOp (x : World) (c : Command) : World :=
  ⟨c.target, if c.right then x.pos + 1 else x.pos - 1,
   fun j => if j = x.pos then c.mark else x.cells j⟩

def one (text : String) (x : World) : World :=
  applyOp x (parse text x.state (x.cells x.pos))

def after (text : String) : Nat → World
  | 0 => blank
  | n+1 => one text (after text n)

def encoding : Row → String
  | .r59 => "1RB---_0RC0LA_1LD0RB_1LE0RF_1LF1LC_1LB0LD"
  | .r73 => "1RB0LE_1RC0LD_1RD1RA_1RE0RB_0LA0RF_1LE---"
  | .r348 => "1RB0LC_1RC1RE_1RD0RA_0LE0RF_1RA0LD_1LD---"

def number : State → Nat
  | .a => 0 | .b => 1 | .c => 2 | .d => 3 | .e => 4 | .f => 5 | .stop => 6

def project (p : Op) : Command := ⟨p.write, p.goRight, number p.next⟩

theorem literal_table (m : Row) (s : State) (b : Bool) :
    parse (encoding m) (number s) b = project (lookup m s b) := by
  cases m <;> cases s <;> cases b <;> rfl

def digit (s : Half) (n : Nat) : Bool := s[n]?.getD false

theorem digit0 (s : Half) : digit s 0 = readBit s := by cases s <;> simp [digit,readBit,o]

theorem digit_tail (s : Half) (n : Nat) :
    digit (drop s) n = digit s (n+1) := by cases s <;> simp [digit,drop]

theorem digit_put0 (s : Half) (b : Bool) : digit (put b s) 0 = b := by
  cases s <;> cases b <;> rfl

theorem digit_put (s : Half) (b : Bool) (n : Nat) :
    digit (put b s) (n+1) = digit s n := by
  cases s <;> cases b <;> simp [put,digit,i,o]

structure Agrees (r : Raw) (x : World) : Prop where
  control : x.state = number r.s
  head : x.cells x.pos = r.head
  left : ∀ n : Nat, x.cells (x.pos - ((n:Int)+1)) = digit r.left n
  right : ∀ n : Nat, x.cells (x.pos + ((n:Int)+1)) = digit r.right n

theorem initial : Agrees blankStart blank := by
  constructor
  · rfl
  · rfl
  · intro n; simp [blankStart,blank,blankHalf,digit]
  · intro n; simp [blankStart,blank,blankHalf,digit]

def move (r : Raw) (p : Op) : Raw :=
  if p.goRight then
    ⟨p.next, put p.write r.left, readBit r.right, drop r.right⟩
  else
    ⟨p.next, drop r.left, readBit r.left, put p.write r.right⟩

theorem step_eq (m : Row) (r : Raw) : step m r = move r (lookup m r.s r.head) := by
  cases r with
  | mk s l b t =>
    rw [step]
    change _ = move _ (lookup m s b)
    cases lookup m s b with
    | mk w d u => cases d <;> rfl

theorem synchroniseR {r : Raw} {x : World} (h : Agrees r x) (w : Bool) (s : State) :
    Agrees (move r ⟨w,true,s⟩) (applyOp x ⟨w,true,number s⟩) := by
  constructor
  · rfl
  · change (if x.pos + 1 = x.pos then w else x.cells (x.pos+1)) = readBit r.right
    rw [if_neg (by omega), ← digit0]
    exact h.right 0
  · intro n
    change (if x.pos+1-((n:Int)+1) = x.pos then w else
      x.cells (x.pos+1-((n:Int)+1))) = digit (put w r.left) n
    cases n with
    | zero => rw [if_pos (by omega), digit_put0]
    | succ n =>
      rw [if_neg (by omega),digit_put,show x.pos+1-((n.succ:Int)+1)=x.pos-((n:Int)+1) by omega]
      exact h.left n
  · intro n
    change (if x.pos+1+((n:Int)+1) = x.pos then w else
      x.cells (x.pos+1+((n:Int)+1))) = digit (drop r.right) n
    rw [if_neg (by omega),digit_tail,show x.pos+1+((n:Int)+1)=x.pos+((n.succ:Int)+1) by omega]
    exact h.right (n+1)

theorem synchroniseL {r : Raw} {x : World} (h : Agrees r x) (w : Bool) (s : State) :
    Agrees (move r ⟨w,false,s⟩) (applyOp x ⟨w,false,number s⟩) := by
  constructor
  · rfl
  · change (if x.pos - 1 = x.pos then w else x.cells (x.pos-1)) = readBit r.left
    rw [if_neg (by omega), ← digit0]
    exact h.left 0
  · intro n
    change (if x.pos-1-((n:Int)+1) = x.pos then w else
      x.cells (x.pos-1-((n:Int)+1))) = digit (drop r.left) n
    rw [if_neg (by omega),digit_tail,show x.pos-1-((n:Int)+1)=x.pos-((n.succ:Int)+1) by omega]
    exact h.left (n+1)
  · intro n
    change (if x.pos-1+((n:Int)+1) = x.pos then w else
      x.cells (x.pos-1+((n:Int)+1))) = digit (put w r.right) n
    cases n with
    | zero => rw [if_pos (by omega), digit_put0]
    | succ n =>
      rw [if_neg (by omega),digit_put,show x.pos-1+((n.succ:Int)+1)=x.pos+((n:Int)+1) by omega]
      exact h.right n

theorem consistent (m : Row) {x : World} {r : Raw} (h : Agrees r x) :
    Agrees (step m r) (one (encoding m) x) := by
  rw [step_eq, one, h.control, h.head, literal_table]
  cases lookup m r.s r.head with
  | mk w dir s =>
    cases dir
    · exact synchroniseL h w s
    · exact synchroniseR h w s

theorem same (m : Row) (n : Nat) :
    Agrees (run m n blankStart) (after (encoding m) n) := by
  induction n with
  | zero => exact initial
  | succ n ih =>
    rw [run_add,after]
    exact consistent m ih

theorem transfer (m : Row) (h : Nonhalts m) (n : Nat) : (after (encoding m) n).state < 6 := by
  rw [(same m n).control]
  have := h n
  cases e : (run m n blankStart).s <;> try decide
  exact False.elim (this e)

end BB.Spec

