import EightWeightProductList

namespace SunDistinctPowers.EightLocal

def sixCompositeCandidates : List ℕ :=
  [121,143,169,187,209,221,247,253,299,319,323,391,407,451,473,481,517,
    529,551,589,671,899,1079,1271]

private def candidateOKFor (D : List ℕ) (d : ℕ) : Bool :=
  if 1 < d ∧ Nat.Coprime d 210 ∧ ¬ d.Prime then
    !(D.any (fun n => n % d = 0)) || sixCompositeCandidates.contains d
  else true

def sixCandidateOK (d : ℕ) : Bool := candidateOKFor (productDifferences 6 4) d

private theorem candidateOKFor_sound (D : List ℕ) (d t : ℕ)
    (hcheck : candidateOKFor D d = true)
    (hd : 1 < d) (hc : Nat.Coprime d 210) (hprime : ¬ d.Prime)
    (ht : t ∈ D) (hv : d ∣ t) : d ∈ sixCompositeCandidates := by
  have hM : D.any (fun n => decide (n % d = 0)) = true :=
    List.any_eq_true.mpr ⟨t,ht,decide_eq_true (Nat.mod_eq_zero_of_dvd hv)⟩
  rw [candidateOKFor,if_pos ⟨hd,hc,hprime⟩,hM] at hcheck
  change sixCompositeCandidates.contains d = true at hcheck
  exact List.contains_iff_mem.mp hcheck

private theorem generic_candidate_sound {m k d a b : ℕ}
    (hcheck : candidateOKFor (productDifferences m k) d = true)
    (hd : 1 < d) (hc : Nat.Coprime d 210) (hprime : ¬ d.Prime)
    (ha : a ∈ weightProducts m k) (hb : b ∈ weightProducts m k)
    (hlt : b < a) (hv : d ∣ a-b) : d ∈ sixCompositeCandidates := by
  exact candidateOKFor_sound _ _ _ hcheck hd hc hprime
    (sub_mem_productDifferences ha hb hlt) hv

set_option maxRecDepth 24000 in
set_option maxHeartbeats 1000000 in
theorem sixCandidateOK_sound {d a b : ℕ} (hcheck : sixCandidateOK d = true)
    (hd : 1 < d) (hc : Nat.Coprime d 210) (hprime : ¬ d.Prime)
    (ha : a ∈ weightProducts 6 4) (hb : b ∈ weightProducts 6 4)
    (hlt : b < a) (hv : d ∣ a-b) : d ∈ sixCompositeCandidates := by
  unfold sixCandidateOK at hcheck
  exact @generic_candidate_sound 6 4 d a b hcheck hd hc hprime ha hb hlt hv
/-- Candidate checks may be partitioned into independently
kernel-checked modulus intervals. -/
def sixCandidateBlock (lo n : ℕ) : Bool :=
  (List.range' lo n).all sixCandidateOK

theorem sixCandidateBlock_sound {lo n d : ℕ} (h : sixCandidateBlock lo n = true)
    (hlo : lo ≤ d) (hhi : d < lo+n) : sixCandidateOK d = true := by
  apply List.all_eq_true.mp h
  exact List.mem_range'.mpr ⟨d-lo,by omega,by omega⟩

#print axioms sixCandidateBlock_sound
#print axioms sub_mem_productDifferences
#print axioms sixCandidateOK_sound
end SunDistinctPowers.EightLocal
