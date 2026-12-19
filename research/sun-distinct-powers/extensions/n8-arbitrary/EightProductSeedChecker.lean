import EightCompactSeedChecker
import EightWeightProductList

namespace SunDistinctPowers.EightLocal.SeedChecker

/-- Exact ordered bounded factorizations; recursion usually has very
few branches because only divisors of the target product are allowed. -/
def factorLists (m : ℕ) : ℕ → ℕ → List (List ℕ)
  | 0, p => if p=1 then [[]] else []
  | k+1, p =>
    (List.range' 1 m).flatMap fun a =>
      if a ∣ p then (factorLists m k (p/a)).map (List.cons a) else []

theorem mem_factorLists {m k p : ℕ} {a : List ℕ} (hn : a.length = k)
    (hp : a.prod = p) (h : ∀ x ∈ a, 1 ≤ x ∧ x ≤ m) :
    a ∈ factorLists m k p := by
  induction k generalizing p a with
  | zero =>
    have hh : a = [] := List.length_eq_zero_iff.mp hn
    subst a
    simp [factorLists,← hp]
  | succ k ih =>
    cases a with
    | nil => simp at hn
    | cons a as =>
      have ha := h a (by simp)
      have hdiv : a ∣ p := ⟨as.prod,by simpa using hp.symm⟩
      have har : a ∈ List.range' 1 m := List.mem_range'.mpr ⟨a-1,by omega,by omega⟩
      have he : as.prod = p/a := by
        rw [← hp,List.prod_cons,Nat.mul_comm,Nat.mul_div_cancel _ (by omega : 0<a)]
      exact List.mem_flatMap.mpr ⟨a,har,by
        simp only [factorLists,if_pos hdiv,List.mem_map]
        exact ⟨as,ih (by simpa using hn) he (by intro b hb; exact h b (by simp [hb])),rfl⟩⟩

/-- Before expanding anything, discard product pairs whose difference
cannot be a nonzero multiple of the target modulus. -/
def productPairs (m d k : ℕ) : List (ℕ × ℕ) :=
  let P := weightProductsList m k
  P.flatMap fun a =>
    (P.filter fun b => a ≠ b ∧ a%d=b%d).map fun b => (a,b)

def labelPairs (m d k : ℕ) : List (List ℕ × List ℕ) :=
  (productPairs m d k).flatMap fun p =>
    (factorLists m k p.1).flatMap fun a =>
      (factorLists m k p.2).map fun b => (a,b)

theorem mem_labelPairs {m d k : ℕ} {a b : List ℕ}
    (ha : a.length = k) (hb : b.length = k)
    (ha' : ∀ x ∈ a, 1 ≤ x ∧ x ≤ m) (hb' : ∀ x ∈ b, 1 ≤ x ∧ x ≤ m)
    (hA : a.prod ∈ weightProductsList m k) (hB : b.prod ∈ weightProductsList m k)
    (hne : a.prod ≠ b.prod) (hc : a.prod % d = b.prod % d) :
    (a,b) ∈ labelPairs m d k := by
  apply List.mem_flatMap.mpr
  refine ⟨(a.prod,b.prod),?_,?_⟩
  · exact List.mem_flatMap.mpr ⟨a.prod,hA,List.mem_map.mpr
      ⟨b.prod,List.mem_filter.mpr ⟨hB,decide_eq_true ⟨hne,hc⟩⟩,rfl⟩⟩
  · exact List.mem_flatMap.mpr ⟨a,mem_factorLists ha rfl ha',List.mem_map.mpr
      ⟨b,mem_factorLists hb rfl hb',rfl⟩⟩

def normalizedVertices (m d : ℕ) (a b : List ℕ) : List ℕ :=
  let inv := (List.range m).map (fun w => inverse d (w+1))
  ((a.zip b).scanl (fun x e => (x*e.1*inv[e.2-1]!)%d) 1).dropLast

def chordless (m d : ℕ) (s : List ℕ) : Bool :=
  s.zipIdx.all fun (a,i) => s.zipIdx.all fun (b,j) =>
    if i+1 < j ∧ j+1 < s.length+i then pairScoreNat m d a b = 0 else true

def productSeedBoundOK (m d k : ℕ) : Bool :=
  (labelPairs m d k).all fun (a,b) =>
    let s := normalizedVertices m d a b
    if s.Nodup ∧ chordless m d s then seedBudget m d s < 2*m*(m-1) else true

#print axioms mem_factorLists
#print axioms mem_labelPairs
end SunDistinctPowers.EightLocal.SeedChecker
