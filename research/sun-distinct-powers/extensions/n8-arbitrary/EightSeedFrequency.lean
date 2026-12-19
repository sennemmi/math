import EightProductSeedChecker

namespace SunDistinctPowers.EightLocal.SeedChecker

/-- Every ordered pair of distinct rows contributes its ratio once;
equal ratios deliberately appear with their actual multiplicity. -/
def ratioBag (m d : ℕ) : List ℕ :=
  let inv := (List.range m).map (fun w => inverse d (w+1))
  (List.range m).flatMap fun i =>
    ((List.range m).filter fun j => j≠i).map fun j => ((i+1)*inv[j]!) % d

/-- Compute cross scores by counting multiplicities of a ratio image,
not by repeatedly scanning all pairs of weights for each exterior
vertex. This form is convenient for small kernel certificates. -/
def seedBudgetBag (m d : ℕ) (R s : List ℕ) : ℕ :=
  let q := m-s.length
  let bag := s.flatMap fun a => R.map fun r => (a*r)%d
  let ext := bag.filter fun b => !s.contains b
  let scores := ext.eraseDups.map (fun b => ext.count b)
  let M := scores.foldl Nat.max 0
  let r := if M=0 then 0 else (scores.filter fun n => n=M).length
  (s.map fun b => bag.count b).sum + q*(q-1)*3 + 2*(q*(M-1)+min q r)

def insertSeed (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insertSeed x ys

def shortlistSeeds (m d k : ℕ) : List (List ℕ) :=
  ((labelPairs m d k).filterMap fun (a,b) =>
    let s := normalizedVertices m d a b
    if s.Nodup ∧ chordless m d s then some (s.foldr insertSeed []) else none).eraseDups

end SunDistinctPowers.EightLocal.SeedChecker
