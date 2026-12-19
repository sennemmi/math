import EightWeightProductList
import SixProductCandidateChecker

namespace SunDistinctPowers.EightLocal

/-- Check only whether a small putative minimal factor exists; no
primality decider or recursion through minFac is evaluated. -/
def sixDivisorGuard (d : ℕ) : Bool :=
  (List.range' 10 27).any fun p => d % p = 0 ∧ p*p ≤ d

theorem sixDivisorGuard_true {d : ℕ} (hd : 1 < d) (hupper : d ≤ 1296)
    (hmin : 9 < d.minFac) (hcomp : ¬ d.Prime) :
    sixDivisorGuard d = true := by
  have hSq := Nat.minFac_sq_le_self (by omega : 0<d) hcomp
  have h36 : d.minFac ≤ 36 := by
    by_contra! he
    have h37 : 37 ≤ d.minFac := by omega
    have hh : 37*37 ≤ d.minFac*d.minFac := Nat.mul_le_mul h37 h37
    rw [pow_two] at hSq
    omega
  apply List.any_eq_true.mpr
  exact ⟨d.minFac,List.mem_range'.mpr ⟨d.minFac-10,by omega,by omega⟩,
    decide_eq_true ⟨Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd d),by simpa [pow_two] using hSq⟩⟩

def fastCandidateWith (D : List ℕ) (d : ℕ) : Bool :=
  sixCompositeCandidates.contains d ||
    !(decide (Nat.Coprime d 210) && sixDivisorGuard d && D.any (fun r => r % d = 0))

theorem fastCandidateWith_sound {D : List ℕ} {d t : ℕ}
    (h : fastCandidateWith D d = true) (hcop : Nat.Coprime d 210)
    (hg : sixDivisorGuard d = true) (ht : t ∈ D) (hdiv : d ∣ t) :
    d ∈ sixCompositeCandidates := by
  have hp : D.any (fun r => decide (r % d = 0)) = true :=
    List.any_eq_true.mpr ⟨t,ht,decide_eq_true (Nat.mod_eq_zero_of_dvd hdiv)⟩
  simpa [fastCandidateWith,hcop,hg,hp] using h

def fastCandidateBlock (D : List ℕ) (start len : ℕ) : Bool :=
  (List.range' start len).all (fastCandidateWith D)

theorem fastCandidateBlock_sound {D : List ℕ} {start len d : ℕ}
    (h : fastCandidateBlock D start len = true) (h₀ : start ≤ d) (h₁ : d < start+len) :
    fastCandidateWith D d = true :=
  List.all_eq_true.mp h d (List.mem_range'.mpr ⟨d-start,by omega,by omega⟩)

#print axioms sixDivisorGuard_true
#print axioms fastCandidateWith_sound
end SunDistinctPowers.EightLocal