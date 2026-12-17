import Word

/- Three literal six-state, two-symbol TMs, on a bi-infinite blank tape.
   The lookup function takes the ACTUAL state and symbol. Only the encoding
   of the four-stack notation mirrors tape order or renames states. -/
namespace BB
set_option Elab.async false

inductive Row where | r59 | r73 | r348 deriving DecidableEq, Repr
inductive State where | a | b | c | d | e | f | stop deriving DecidableEq, Repr
structure Op where
  write : Bool
  goRight : Bool
  next : State

def haltOp : Op := ⟨i,i,.stop⟩
def lookup (m : Row) (s : State) (b : Bool) : Op :=
  match m, s with
  -- 1RB---_0RC0LA_1LD0RB_1LE0RF_1LF1LC_1LB0LD
  | .r59, .a => if b then haltOp else ⟨i,i,.b⟩
  | .r59, .b => if b then ⟨o,o,.a⟩ else ⟨o,i,.c⟩
  | .r59, .c => if b then ⟨o,i,.b⟩ else ⟨i,o,.d⟩
  | .r59, .d => if b then ⟨o,i,.f⟩ else ⟨i,o,.e⟩
  | .r59, .e => if b then ⟨i,o,.c⟩ else ⟨i,o,.f⟩
  | .r59, .f => if b then ⟨o,o,.d⟩ else ⟨i,o,.b⟩
  -- 1RB0LE_1RC0LD_1RD1RA_1RE0RB_0LA0RF_1LE---
  | .r73, .a => if b then ⟨o,o,.e⟩ else ⟨i,i,.b⟩
  | .r73, .b => if b then ⟨o,o,.d⟩ else ⟨i,i,.c⟩
  | .r73, .c => if b then ⟨i,i,.a⟩ else ⟨i,i,.d⟩
  | .r73, .d => if b then ⟨o,i,.b⟩ else ⟨i,i,.e⟩
  | .r73, .e => if b then ⟨o,i,.f⟩ else ⟨o,o,.a⟩
  | .r73, .f => if b then haltOp else ⟨i,o,.e⟩
  -- 1RB0LC_1RC1RE_1RD0RA_0LE0RF_1RA0LD_1LD---
  | .r348, .a => if b then ⟨o,o,.c⟩ else ⟨i,i,.b⟩
  | .r348, .b => if b then ⟨i,i,.e⟩ else ⟨i,i,.c⟩
  | .r348, .c => if b then ⟨o,i,.a⟩ else ⟨i,i,.d⟩
  | .r348, .d => if b then ⟨o,i,.f⟩ else ⟨o,o,.e⟩
  | .r348, .e => if b then ⟨o,o,.d⟩ else ⟨i,i,.a⟩
  | .r348, .f => if b then haltOp else ⟨i,o,.d⟩
  | _, .stop => ⟨b,i,.stop⟩

/-- Left and right half-tapes are nearest cell first, excluding head. -/
abbrev Half := W
def blankHalf : Half := []
def readBit : Half → Bool
  | [] => o
  | h::_ => h
def put (b : Bool) (s : Half) : Half :=
  -- All cells beyond a finite word are blank. Omit trailing padding.
  match s with
  | [] => if b then [i] else []
  | _::_ => b :: s
def drop (s : Half) : Half := s.tail

structure Raw where
  s : State
  left : Half
  head : Bool
  right : Half

def blankStart : Raw := ⟨.a, blankHalf, o, blankHalf⟩
def step (m : Row) : Raw → Raw
  | ⟨s, l, h, r⟩ =>
    match lookup m s h with
    | ⟨b, true, dst⟩ => ⟨dst, put b l, readBit r, drop r⟩
    | ⟨b, false, dst⟩ => ⟨dst, drop l, readBit l, put b r⟩

def run (m : Row) : Nat → Raw → Raw
  | 0, x => x
  | n+1, x => run m n (step m x)

def Nonhalts (m : Row) : Prop := ∀ n : Nat, (run m n blankStart).s ≠ .stop

theorem run_add (m : Row) (a b : Nat) (x : Raw) :
    run m (a+b) x = run m b (run m a x) := by
  induction a generalizing x with
  | zero => simp [run]
  | succ a ih => rw [Nat.succ_add, run, run, ih]

theorem stop_stays (m : Row) (n : Nat) (x : Raw) (h : x.s = .stop) :
    (run m n x).s = .stop := by
  induction n generalizing x with
  | zero => exact h
  | succ n ih =>
    apply ih (step m x)
    cases x with
    | mk s l b r =>
      change s = .stop at h
      subst s
      cases m <;> rfl

def actual (m : Row) (mode : Ctrl) : State :=
  match m, mode with
  | .r59, .q => .c
  | .r59, .d => .d
  | .r59, .e => .e
  | .r59, .f => .f
  | .r73, .q => .a
  | .r73, .d => .b
  | .r73, .e => .c
  | .r73, .f => .d

  | .r348, .q => .e
  | .r348, .d => .a
  | .r348, .e => .b
  | .r348, .f => .c

def leftBits (l : W) : Half := l.foldl (fun t b => put b t) blankHalf
def tailBits : W → Half
  | [] => [i]
  | b :: w => b :: i :: i :: tailBits w

def asRaw (m : Row) (c : Ctrl) (l : Half) (h : Bool) (r : Half) : Raw :=
  match m with
  | .r59 => ⟨actual m c, l, h, r⟩
  | _    => ⟨actual m c, r, h, l⟩

def locate (m : Row) (mode : Ctrl) (l : Half) (r : Half) : Raw :=
  match mode with
  | .q => asRaw m .q l (readBit r) (drop r)
  | .d => asRaw m .d (drop l) (readBit l) r
  | .e => asRaw m .e (drop l) (readBit l) (put i r)
  | .f => asRaw m .f (drop l) (readBit l) (put i (put i r))

def decodeOver (m : Row) (l : Half) (x : Form) : Raw :=
  locate m x.ctrl (x.left.foldl (fun t b => put b t) l) (tailBits x.right)

def decode (m : Row) (x : Form) : Raw := decodeOver m [] x

theorem decode_pre (m : Row) (l : W) (x : Form) :
    decode m (l ◁ x) = decodeOver m (leftBits l) x := by
  simp [decode, decodeOver, leftBits, blankHalf, pre, List.foldl_append]

theorem decode_safe (m : Row) (x : Form) : (decode m x).s ≠ .stop := by
  cases x with
  | mk l mode r => cases m <;> cases mode <;> simp [decode, decodeOver, locate, asRaw, actual]

def Rel (m : Row) (x y : Form) : Prop :=
  ∃ n : Nat, 0 < n ∧ run m n (decode m x) = decode m y

def Entrance (m : Row) (x : Form) : Prop :=
  ∃ n : Nat, run m n blankStart = decode m x

theorem rel_trans {m : Row} {x y z : Form}
    (xy : Rel m x y) (yz : Rel m y z) : Rel m x z := by
  obtain ⟨a, pa, ha⟩ := xy
  obtain ⟨b, pb, hb⟩ := yz
  exact ⟨a+b, Nat.add_pos_left pa b, by rw [run_add, ha, hb]⟩

theorem nohalt (m : Row) (I : Form → Prop)
    (cl : ∀ x, I x → ∃ y, Rel m x y ∧ I y)
    (x : Form) (hx : I x) (hstart : Entrance m x) : Nonhalts m := by
  have later (n : Nat) : ∃ k ≥ n, ∃ z, I z ∧ run m k blankStart = decode m z := by
    induction n with
    | zero =>
      obtain ⟨k, hk⟩ := hstart
      exact ⟨k, Nat.zero_le k, x, hx, hk⟩
    | succ n ih =>
      obtain ⟨k, le, z, hz, he⟩ := ih
      obtain ⟨y, ⟨t, pos, ht⟩, hy⟩ := cl z hz
      exact ⟨k+t, Nat.add_le_add le pos, y, hy, by rw [run_add, he, ht]⟩
  intro n halted
  obtain ⟨k, le, z, _, h⟩ := later n
  have hstop := stop_stays m (k-n) _ halted
  rw [← run_add, Nat.add_sub_of_le le, h] at hstop
  exact decode_safe m z hstop

private theorem s59a0 (l r : W) : step .r59 ⟨.a,l,o,r⟩ = ⟨.b,put i l, readBit r, drop r⟩ := rfl

private theorem s59b0 (l r : W) : step .r59 ⟨.b,l,o,r⟩ = ⟨.c,put o l, readBit r, drop r⟩ := rfl
private theorem s59b1 (l r : W) : step .r59 ⟨.b,l,i,r⟩ = ⟨.a,drop l, readBit l, put o r⟩ := rfl
private theorem s59c0 (l r : W) : step .r59 ⟨.c,l,o,r⟩ = ⟨.d,drop l, readBit l, put i r⟩ := rfl
private theorem s59c1 (l r : W) : step .r59 ⟨.c,l,i,r⟩ = ⟨.b,put o l, readBit r, drop r⟩ := rfl
private theorem s59d0 (l r : W) : step .r59 ⟨.d,l,o,r⟩ = ⟨.e,drop l, readBit l, put i r⟩ := rfl
private theorem s59d1 (l r : W) : step .r59 ⟨.d,l,i,r⟩ = ⟨.f,put o l, readBit r, drop r⟩ := rfl
private theorem s59e0 (l r : W) : step .r59 ⟨.e,l,o,r⟩ = ⟨.f,drop l, readBit l, put i r⟩ := rfl
private theorem s59e1 (l r : W) : step .r59 ⟨.e,l,i,r⟩ = ⟨.c,drop l, readBit l, put i r⟩ := rfl
private theorem s59f0 (l r : W) : step .r59 ⟨.f,l,o,r⟩ = ⟨.b,drop l, readBit l, put i r⟩ := rfl
private theorem s59f1 (l r : W) : step .r59 ⟨.f,l,i,r⟩ = ⟨.d,drop l, readBit l, put o r⟩ := rfl
private theorem s73a0 (l r : W) : step .r73 ⟨.a,l,o,r⟩ = ⟨.b,put i l, readBit r, drop r⟩ := rfl
private theorem s73a1 (l r : W) : step .r73 ⟨.a,l,i,r⟩ = ⟨.e,drop l, readBit l, put o r⟩ := rfl
private theorem s73b0 (l r : W) : step .r73 ⟨.b,l,o,r⟩ = ⟨.c,put i l, readBit r, drop r⟩ := rfl
private theorem s73b1 (l r : W) : step .r73 ⟨.b,l,i,r⟩ = ⟨.d,drop l, readBit l, put o r⟩ := rfl
private theorem s73c0 (l r : W) : step .r73 ⟨.c,l,o,r⟩ = ⟨.d,put i l, readBit r, drop r⟩ := rfl
private theorem s73c1 (l r : W) : step .r73 ⟨.c,l,i,r⟩ = ⟨.a,put i l, readBit r, drop r⟩ := rfl
private theorem s73d0 (l r : W) : step .r73 ⟨.d,l,o,r⟩ = ⟨.e,put i l, readBit r, drop r⟩ := rfl
private theorem s73d1 (l r : W) : step .r73 ⟨.d,l,i,r⟩ = ⟨.b,put o l, readBit r, drop r⟩ := rfl
private theorem s73e0 (l r : W) : step .r73 ⟨.e,l,o,r⟩ = ⟨.a,drop l, readBit l, put o r⟩ := rfl
private theorem s73e1 (l r : W) : step .r73 ⟨.e,l,i,r⟩ = ⟨.f,put o l, readBit r, drop r⟩ := rfl
private theorem s73f0 (l r : W) : step .r73 ⟨.f,l,o,r⟩ = ⟨.e,drop l, readBit l, put i r⟩ := rfl

private theorem s348a0 (l r : W) : step .r348 ⟨.a,l,o,r⟩ = ⟨.b,put i l, readBit r, drop r⟩ := rfl
private theorem s348a1 (l r : W) : step .r348 ⟨.a,l,i,r⟩ = ⟨.c,drop l, readBit l, put o r⟩ := rfl
private theorem s348b0 (l r : W) : step .r348 ⟨.b,l,o,r⟩ = ⟨.c,put i l, readBit r, drop r⟩ := rfl
private theorem s348b1 (l r : W) : step .r348 ⟨.b,l,i,r⟩ = ⟨.e,put i l, readBit r, drop r⟩ := rfl
private theorem s348c0 (l r : W) : step .r348 ⟨.c,l,o,r⟩ = ⟨.d,put i l, readBit r, drop r⟩ := rfl
private theorem s348c1 (l r : W) : step .r348 ⟨.c,l,i,r⟩ = ⟨.a,put o l, readBit r, drop r⟩ := rfl
private theorem s348d0 (l r : W) : step .r348 ⟨.d,l,o,r⟩ = ⟨.e,drop l, readBit l, put o r⟩ := rfl
private theorem s348d1 (l r : W) : step .r348 ⟨.d,l,i,r⟩ = ⟨.f,put o l, readBit r, drop r⟩ := rfl
private theorem s348e0 (l r : W) : step .r348 ⟨.e,l,o,r⟩ = ⟨.a,put i l, readBit r, drop r⟩ := rfl
private theorem s348e1 (l r : W) : step .r348 ⟨.e,l,i,r⟩ = ⟨.d,drop l, readBit l, put o r⟩ := rfl
private theorem s348f0 (l r : W) : step .r348 ⟨.f,l,o,r⟩ = ⟨.d,drop l, readBit l, put i r⟩ := rfl


theorem put_one (l : Half) : put i l = i::l := by cases l <;> rfl
theorem put_zero_tail (w : W) : put o (tailBits w) = o :: tailBits w := by cases w <;> rfl
theorem put_cons (b a : Bool) (w : W) : put b (a::w) = b::a::w := rfl
theorem put_o_nil : put o [] = [] := rfl
theorem drop_put (b : Bool) (l : Half) : drop (put b l) = l := by cases b <;> cases l <;> rfl
theorem read_put (b : Bool) (l : Half) : readBit (put b l) = b := by cases b <;> cases l <;> rfl
theorem drop_cons (b : Bool) (l : Half) : drop (b::l) = l := rfl
theorem read_cons (b : Bool) (l : Half) : readBit (b::l) = b := rfl
theorem drop_nil : drop [] = [] := rfl
theorem read_nil : readBit [] = o := rfl
macro "micro_step" : tactic => `(tactic| simp only [decode, decodeOver, Q, D, E, F, P, U, J, L, pre, A, C, Bool.not, locate, asRaw, actual, tailBits, blankHalf, List.append_nil, List.cons_append, List.nil_append, List.foldl, blankStart, run, s59a0, s59b0, s59b1, s59c0, s59c1, s59d0, s59d1, s59e0, s59e1, s59f0, s59f1, s73a0, s73a1, s73b0, s73b1, s73c0, s73c1, s73d0, s73d1, s73e0, s73e1, s73f0, s348a0, s348a1, s348b0, s348b1, s348c0, s348c1, s348d0, s348d1, s348e0, s348e1, s348f0, put_one, put_zero_tail, put_o_nil, put_cons, drop_put, read_put, drop_cons, read_cons, drop_nil, read_nil, if_true, if_false, Bool.false_eq_true])


/- Micro-certificates. Left context is arbitrary; no finite bound on
   the length of either stack is assumed. All use definitional equality. -/
set_option maxRecDepth 12000
set_option maxHeartbeats 4500000

private theorem local_run (m : Row) (n : Nat) {x y : Form} (hp : 0 < n)
    (eq : ∀ l : Half, run m n (decodeOver m l x) = decodeOver m l y) :
    Local (Rel m) x y := by
  intro l
  exact ⟨n, hp, by rw [decode_pre, decode_pre]; exact eq _⟩

private theorem law_q0 (m : Row) :
    ∀ w, Local (Rel m) (Q (o::w)) (D (i::w)) := by
  intro w
  apply local_run m 1 (by decide)
  intro l
  cases m <;> micro_step

private theorem law_q1b (m : Row) :
    ∀ b w, Local (Rel m) (Q (i::b::w)) (P b ◁ Q w) := by
  intro b w
  cases b
  · apply local_run m 10 (by decide)
    intro l
    cases m <;> micro_step
  · apply local_run m 12 (by decide)
    intro l
    cases m <;> micro_step

private theorem law_q1 (m : Row) :
    Local (Rel m) (Q [i]) (E [o]) := by
  apply local_run m 15 (by decide)
  intro l
  cases m <;> micro_step

private theorem law_pd (m : Row) :
    ∀ b w, w ≠ [] → Local (Rel m) (P b ◁ D w) (D (o::(!b)::w)) := by
  intro b w _
  cases b
  · apply local_run m 6 (by decide)
    intro l
    cases m <;> micro_step
  · apply local_run m 8 (by decide)
    intro l
    cases m <;> micro_step

private theorem law_ud (m : Row) :
    ∀ w, w ≠ [] → Local (Rel m) (U ◁ D w) (C w) := by
  intro w _
  apply local_run m 1 (by decide)
  intro l
  cases m <;> micro_step

private theorem law_jd (m : Row) :
    ∀ w, w ≠ [] → Local (Rel m) (J ◁ D w) (Q (i::w)) := by
  intro w _
  apply local_run m 2 (by decide)
  intro l
  cases m <;> micro_step

private theorem law_pc (m : Row) :
    ∀ b w, Local (Rel m) (P b ◁ C (o::w)) (C (o::(!b)::(!b)::w)) := by
  intro b w
  cases b
  · apply local_run m 26 (by decide)
    intro l
    cases m <;> micro_step
  · apply local_run m 8 (by decide)
    intro l
    cases m <;> micro_step

private theorem law_pc1 (m : Row) :
    ∀ w, Local (Rel m) (P i ◁ C w) (C (o::o::w)) := by
  intro w
  apply local_run m 8 (by decide)
  intro l
  cases m <;> micro_step

private theorem law_pc0 (m : Row) :
    ∀ w, Local (Rel m) (P o ◁ C w) (U ◁ Q (i::o::w)) := by
  intro w
  apply local_run m 8 (by decide)
  intro l
  cases m <;> micro_step

private theorem law_pe0 (m : Row) :
    ∀ w, Local (Rel m) (P o ◁ E w) (A w) := by
  intro w
  apply local_run m 4 (by decide)
  intro l
  cases m <;> micro_step

private theorem law_pe1 (m : Row) :
    ∀ w, Local (Rel m) (P i ◁ E w) (E (o::o::w)) := by
  intro w
  apply local_run m 8 (by decide)
  intro l
  cases m <;> micro_step

private theorem law_pa (m : Row) :
    ∀ b w, Local (Rel m) (P b ◁ A w) (L b ◁ J ◁ Q (i::o::w)) := by
  intro b w
  cases b
  · apply local_run m 4 (by decide)
    intro l
    cases m <;> micro_step
  · apply local_run m 4 (by decide)
    intro l
    cases m <;> micro_step

private theorem law_lc (m : Row) :
    ∀ b w, Local (Rel m) (L b ◁ C w) (D (o::(!b)::w)) := by
  intro b w
  cases b
  · apply local_run m 5 (by decide)
    intro l
    cases m <;> micro_step
  · apply local_run m 7 (by decide)
    intro l
    cases m <;> micro_step

private theorem law_ld0 (m : Row) :
    ∀ w, Local (Rel m) (L o ◁ D (o::w)) (A w) := by
  intro w
  apply local_run m 2 (by decide)
  intro l
  cases m <;> micro_step

private theorem law_ld1 (m : Row) :
    ∀ w, Local (Rel m) (L i ◁ D (o::w)) (E (o::o::w)) := by
  intro w
  apply local_run m 6 (by decide)
  intro l
  cases m <;> micro_step

private theorem law_la1 (m : Row) :
    ∀ w, Local (Rel m) (L i ◁ A w) (U ◁ J ◁ Q (i::o::w)) := by
  intro w
  apply local_run m 4 (by decide)
  intro l
  cases m <;> micro_step

private theorem law_la0 (m : Row) :
    ∀ w, Local (Rel m) (L o ◁ A w) ([i,o,o,i,o] ◁ Q (i::o::w)) := by
  intro w
  apply local_run m 4 (by decide)
  intro l
  cases m <;> micro_step

private theorem law_ldu (m : Row) :
    ∀ w, w ≠ [] → Local (Rel m) ([i,o,o,i,o] ◁ D w) (C (i::w)) := by
  intro w _
  apply local_run m 4 (by decide)
  intro l
  cases m <;> micro_step

private theorem law_pq10 (m : Row) :
    ∀ b, Local (Rel m) (P b ◁ Q [i,o]) (D [o,!b,o,o,o]) := by
  intro b
  cases b
  · apply local_run m 45 (by decide)
    intro l
    cases m <;> micro_step
  · apply local_run m 47 (by decide)
    intro l
    cases m <;> micro_step

private theorem law_pq11 (m : Row) :
    ∀ b, Local (Rel m) (P b ◁ Q [i,i]) (D [o,!b,o,o,o,o]) := by
  intro b
  cases b
  · apply local_run m 89 (by decide)
    intro l
    cases m <;> micro_step
  · apply local_run m 91 (by decide)
    intro l
    cases m <;> micro_step

private theorem law_db (m : Row) :
    ∀ w, w ≠ [] → (Rel m) (D w) (Q (i::w)) := by
  intro w _
  refine ⟨4, by decide, ?_⟩
  cases m <;> micro_step

private theorem law_cb (m : Row) :
    ∀ w, (Rel m) (C w) (Q (o::w)) := by
  intro w
  refine ⟨1, by decide, ?_⟩
  cases m <;> micro_step

private theorem law_ab (m : Row) :
    ∀ w, (Rel m) (A w) (U ◁ Q (i::o::w)) := by
  intro w
  refine ⟨4, by decide, ?_⟩
  cases m <;> micro_step

instance kernelOf (m : Row) : Kernel (Rel m) where
  tr := rel_trans
  q0 := law_q0 m
  q1b := law_q1b m
  q1 := law_q1 m
  pd := law_pd m
  ud := law_ud m
  jd := law_jd m
  pc := law_pc m
  pc1 := law_pc1 m
  pc0 := law_pc0 m
  pe0 := law_pe0 m
  pe1 := law_pe1 m
  pa := law_pa m
  lc := law_lc m
  ld0 := law_ld0 m
  ld1 := law_ld1 m
  la1 := law_la1 m
  la0 := law_la0 m
  ldu := law_ldu m
  pq10 := law_pq10 m
  pq11 := law_pq11 m
  db := law_db m
  cb := law_cb m
  ab := law_ab m


end BB

