import Mathlib

namespace SunDistinctPowers.EightLocal.SeedChecker

/-- The reduced positive rational edge label together with its value
modulo the concrete order. -/
structure Label where
  num : ℕ
  den : ℕ
  res : ℕ
deriving DecidableEq, BEq, ReflBEq, LawfulBEq

def inverse (d a : ℕ) : ℕ :=
  ((List.range d).find? (fun r => a*r % d = 1)).getD 0

def labels (m d : ℕ) : List Label :=
  let inv := (List.range m).map (fun b => inverse d (b+1))
  ((List.range m).flatMap fun i =>
    ((List.range m).filter fun j => j ≠ i).map fun j =>
      let a := i+1
      let b := j+1
      let g := Nat.gcd a b
      ⟨a/g,b/g,a*inv[j]! % d⟩).eraseDups

def mulMod (d a b : ℕ) := a*b % d

def connected (d : ℕ) (L : List Label) (a b : ℕ) : Bool :=
  L.any (fun R => mulMod d a R.res = b)

private def insertSeed (a : ℕ) : List ℕ → List ℕ
  | [] => [a]
  | b::bs => if a ≤ b then a::b::bs else b::insertSeed a bs

private def closeLabel (d : ℕ) (L : List Label) (path : List ℕ) : Option Label :=
  if 3 ≤ path.length then L.find? (fun r => mulMod d (path.headD 1) r.res = 1) else none

private def finishSeed (path : List ℕ) (a b : ℕ) (r : Label) : List (List ℕ) :=
  if a*r.num ≠ b*r.den then [path.foldr insertSeed []] else []

/-- Structural recursion in the remaining length ensures kernel
reduction and does not trust a separately compiled evaluator. -/
def shortSeedsAux (d : ℕ) (L : List Label) :
    ℕ → List ℕ → ℕ → ℕ → List (List ℕ)
  | 0, path, a, b =>
    match closeLabel d L path with
    | some r => finishSeed path a b r
    | none => []
  | k+1, path, a, b =>
    match closeLabel d L path with
    | some r => finishSeed path a b r
    | none => L.flatMap fun r =>
        let next := mulMod d (path.headD 1) r.res
        if path.contains next || path.tail.dropLast.any (fun z => connected d L z next)
        then []
        else shortSeedsAux d L k (next::path) (a*r.num) (b*r.den)

def shortSeeds (m d maxLen : ℕ) : List (List ℕ) :=
  (shortSeedsAux d (labels m d) (maxLen-1) [1] 1 1).eraseDups

private def normalWeights (m : ℕ) : List ℕ := List.range' 1 m

/-- Match scoring uses the data values alone and counts all ordered
row representations. The two directed contributions of a pair
coincide, so no division is done for the exterior cross sums. -/
def pairScoreNat (m d a b : ℕ) : ℕ :=
  if a=b then 0 else
    ((normalWeights m).flatMap fun i =>
      (normalWeights m).filter fun j => i≠j ∧ (i*a)%d=(j*b)%d).length

def cross (m d : ℕ) (s : List ℕ) (b : ℕ) : ℕ :=
  (s.map fun a => pairScoreNat m d a b).sum

def exteriorNeighbours (m d : ℕ) (s : List ℕ) : List ℕ :=
  (List.filter (fun b => !s.contains b)
    (s.flatMap fun a => (labels m d).map fun (r : Label) => mulMod d a r.res)).eraseDups

/-- Safe split score: only the maximum cross score and its multiplicity
are needed, not a proof that a full set extends a seed in a prescribed order. -/
def seedBudget (m d : ℕ) (s : List ℕ) : ℕ :=
  let q := m-s.length
  let xs := (exteriorNeighbours m d s).map (cross m d s)
  let max := xs.foldl Nat.max 0
  let r := if max=0 then 0 else (xs.filter fun n => n=max).length
  (s.map (cross m d s)).sum + q*(q-1)*3 +
    2*(q*(max-1)+min q r)

def seedBoundOK (m d maxLen : ℕ) : Bool :=
  (shortSeeds m d maxLen).all fun seed => seedBudget m d seed < 2*m*(m-1)

end SunDistinctPowers.EightLocal.SeedChecker
