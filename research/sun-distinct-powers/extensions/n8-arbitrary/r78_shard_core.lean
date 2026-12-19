import Mathlib

/- Search-free numeric certificate interface: this file contains definitions
only. The reductions emitted by r78_generate.py use no foreign evaluator. -/
namespace SunDistinctPowers.EightLocal.R78

structure Tab where
  m : Nat
  d : Nat
  iv : Array Nat
  sc : Array Nat
  nu : Array Nat
  de : Array Nat

def at0 (s : Array Nat) (i : Nat) : Nat := s[i]!
def rows (m : Nat) : List (Nat × Nat) :=
  (List.range' 1 m).flatMap fun i =>
    ((List.range' 1 m).filter fun j => j != i).map (fun j => (i,j))

def tabRange (t : Tab) (lo len : Nat) : Bool :=
  (t.m == 7 || t.m == 8) && (decide (64 < t.d)) &&
  [t.iv.size,t.sc.size,t.nu.size,t.de.size].all (· == t.d) &&
  (List.range' lo len).all fun r =>
    let c := ((rows t.m).filter fun w => w.2*r % t.d == w.1).length
    let a := at0 t.nu r
    let b := at0 t.de r
    let v := at0 t.iv r
    let invOK := if Nat.gcd r t.d == 1 then r*v % t.d == 1 else v == 0
    invOK && at0 t.sc r == c &&
      (c == 0 || (decide (0 < a ∧ a ≤ t.m ∧ 0 < b ∧ b ≤ t.m) &&
                    a != b && b*r % t.d == a))

structure Loc where
  vs : List Nat            -- ascending vertices
  ys : List Nat            -- ALL positive exterior vertices, ordered by (score,y) descending
  picks : List Nat          -- one newly selected value per required child

structure Entry where
  y : Nat
  s : Nat
  u : Nat                  -- count of incident doubling edges

def incidence (t : Tab) (vs : List Nat) (y : Nat) : Entry :=
  let z := vs.foldl (fun (acc : Nat × Nat) x =>
    let h := at0 t.sc ((y * at0 t.iv x) % t.d)
    (acc.1+h,acc.2 + (if t.m == 8 && h == 4 then 1 else 0))) (0,0)
  ⟨y,z.1,z.2⟩

def increasing : List Nat → Bool
  | [] => true
  | [_] => true
  | a::b::bs => decide (a < b) && increasing (b::bs)

def ordered : List Entry → Bool
  | [] => true
  | [_] => true
  | a::b::bs => (decide (b.s < a.s) || (a.s == b.s && decide (b.y < a.y))) && ordered (b::bs)

def ins (v : Nat) : List Nat → List Nat
  | [] => [v]
  | x::xs => if x ≤ v then v::x::xs else x::ins v xs

structure Acc where
  t0 : List Nat
  t1 : List Nat
  t2 : List Nat
  nxt : List Nat

def step (m q T b0 b1 b2 : Nat) (e : Entry) (a : Acc) : Acc :=
  let s1 := e.s - e.u
  let s2 := e.s - 2*e.u
  let keep := decide (0 < q ∧ T ≤ b0+e.s+(a.t0.take (q-1)).sum) &&
    (m != 8 || decide (T ≤ b1+s1+(a.t1.take (q-1)).sum ∧
                         T ≤ b2+s2+(a.t2.take (q-1)).sum))
  ⟨(ins e.s a.t0).take q, (ins s1 a.t1).take q, (ins s2 a.t2).take q,
    if keep then e.y::a.nxt else a.nxt⟩

def localOK (t : Tab) (l : Loc) : Bool :=
  let n := l.vs.length
  let q := t.m-n
  let T := t.m*(t.m-1)
  let inner := l.vs.map (incidence t l.vs)
  let e := l.ys.map (incidence t l.vs)
  let directed := (inner.map Entry.s).sum
  let ddir := (inner.map Entry.u).sum
  let b := directed/2
  let c := ddir/2
  let b0 := b+q*(q-1)+(t.m-6)*(q-1)
  let b1 := (b-c)+q*(q-1)+(q-1)+5
  let b2 := (b-2*c)+q*(q-1)+10
  let a := e.foldr (step t.m q T b0 b1 b2) ⟨[],[],[],[]⟩
  let low := decide (b0+a.t0.sum < T) ||
    (t.m == 8 && decide (b1+a.t1.sum < T ∨ b2+a.t2.sum < T))
  increasing l.vs && l.vs.contains 1 && decide (3 ≤ n ∧ n ≤ t.m ∧ 2^q-1 < t.d) &&
    l.vs.all (fun z => decide (0 < z ∧ z < t.d) && z*at0 t.iv z % t.d == 1) &&
    ordered e && e.all (fun z => decide (z.y < t.d ∧ 0 < z.s) && !l.vs.contains z.y) &&
    directed == 2*b && ddir == 2*c &&
    directed+(e.map Entry.s).sum == n*t.m*(t.m-1) &&
    (if low then l.picks.isEmpty else decide (0 < q ∧ b0 < T) && a.nxt == l.picks)

def linksOK (shape : Array (List Nat)) (i : Nat) (l : Loc) (ids : List Nat) : Bool :=
  decide (i < shape.size) && shape[i]! == l.vs && l.picks.length == ids.length &&
    (l.picks.zip ids).all (fun z =>
      decide (z.2 < i) && shape[z.2]! == ((z.1::l.vs).mergeSort))

def pos (t : Tab) : List Nat := (List.range t.d).filter (fun r => 0 < at0 t.sc r)
def triAt (t : Tab) (v : List (List Nat)) (x y : Nat) : Bool :=
  let r := y*at0 t.iv x % t.d
  if x < y ∧ 0 < at0 t.sc r ∧
    at0 t.nu x * at0 t.nu r * at0 t.de y ≠ at0 t.de x * at0 t.de r * at0 t.nu y then
    let tri := [1,x,y]
    tri.any (fun h =>
      let a := (tri.map (fun z => z*at0 t.iv h % t.d)).mergeSort
      v.contains a)
  else true

def triBlock (t : Tab) (v : List (List Nat)) (lo len : Nat) : Bool :=
  let p := pos t
  ((p.drop lo).take len).all (fun x => p.all (triAt t v x))

/- Lists of genuine products P; order supplies a permutation of positions
because strict increase precludes repeating any position, and length matches. -/
def residueOrder (P : Array Nat) (d : Nat) (ord : List Nat) : Bool :=
  ord.length == P.size && ord.all (fun i => decide (i < P.size)) &&
    increasing (ord.map (fun i => (at0 P i) % d))

def eligible (maxF : Nat) (pp : List Nat) (d : Nat) : Bool :=
  decide (Nat.Coprime d 210) && !pp.contains d &&
    (List.range' 10 (maxF+1-10)).any (fun p => decide (p*p ≤ d ∧ d%p=0))

def guardBlock (maxF : Nat) (pp cover : List Nat) (lo len : Nat) : Bool :=
  (List.range' lo len).all (fun d => !eligible maxF pp d || cover.contains d)

end SunDistinctPowers.EightLocal.R78
