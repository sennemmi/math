import r78_shard_core

/- Each suffix state is a supplied literal, checked against the next supplied
state. No suffix is reconstructed through a child and no tree is searched. -/
namespace SunDistinctPowers.EightLocal.R78

def stride : Nat := 64^5

def slot (w k : Nat) : Nat := w / (stride^k) % stride

def push6 : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | n+1, v, w =>
    let x := w%64
    max x v + 64*push6 n (min x v) (w/64)

def firstSum : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, w => w%64 + firstSum n (w/64)

structure Bases where
  q : Nat
  target : Nat
  b0 : Nat
  b1 : Nat
  b2 : Nat

def stream (t : Tab) (vs : List Nat) (bs : Bases) (pool : Array Nat) :
    List Nat → List Nat → Nat → List Nat → Bool
  | [], [], here, kids => decide (here < pool.size) && at0 pool here == 0 && kids.isEmpty
  | y::ys, later::ids, here, kids =>
    let v := at0 pool later
    let p := incidence t vs y
    let p0 := p.s
    let p1 := p.s - p.u
    let p2 := p.s - 2*p.u
    let z0 := slot v 0
    let z1 := slot v 1
    let z2 := slot v 2
    let expected := push6 bs.q p0 z0 + stride*(push6 bs.q p1 z1) + stride^2*(push6 bs.q p2 z2)
    let viable := decide (bs.target ≤ bs.b0+p0+firstSum (bs.q-1) z0) &&
      (t.m != 8 || decide (bs.target ≤ bs.b1+p1+firstSum (bs.q-1) z1 ∧
                            bs.target ≤ bs.b2+p2+firstSum (bs.q-1) z2))
    (decide (here < pool.size ∧ later < pool.size ∧ p.s < 64)) &&
     at0 pool here == expected &&
     (!viable || kids.head? == some y) &&
     stream t vs bs pool ys ids later (if viable then kids.tail else kids)
  | _, _, _, _ => false

def linearOK (t : Tab) (l : Loc) (pool : Array Nat) (headID : Nat) (tailIDs : List Nat) : Bool :=
  let n := l.vs.length
  let q := t.m-n
  let target := t.m*(t.m-1)
  let inner := l.vs.map (incidence t l.vs)
  let e := l.ys.map (incidence t l.vs)
  let directed := (inner.map Entry.s).sum
  let ddir := (inner.map Entry.u).sum
  let b := directed/2
  let c := ddir/2
  let bs : Bases := ⟨q,target,b+q*(q-1)+(t.m-6)*(q-1),
    (b-c)+q*(q-1)+(q-1)+5,(b-2*c)+q*(q-1)+10⟩
  increasing l.vs && l.vs.contains 1 && decide (3 ≤ n ∧ 0 < q ∧ q ≤ 5 ∧ n+q=t.m ∧ 2^q-1 < t.d) &&
    decide (bs.b0 < target) &&
    l.vs.all (fun z => decide (0 < z ∧ z < t.d) && z*at0 t.iv z % t.d == 1) &&
    ordered e && e.all (fun z => decide (z.y < t.d ∧ 0 < z.s) && !l.vs.contains z.y) &&
    directed == 2*b && ddir == 2*c &&
    directed+(e.map Entry.s).sum == n*t.m*(t.m-1) &&
    stream t l.vs bs pool l.ys tailIDs headID l.picks

end SunDistinctPowers.EightLocal.R78
